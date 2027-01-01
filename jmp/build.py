"""Check the measurement results and the accompanying Lean and replication projects."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
MAIN = BASE / "formalization"
NEW = ROOT / "measurement"
OUT = NEW / "_build"
OBJECTS = OUT / "build"
META = json.loads((NEW / "deps.json").read_text("utf8"))
PROJECT = "JBase JExact JLoss JProjection JFifth JBinary JStrict JTable JBridge JConsequences Audit".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LANG = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1")
LANG.pop("PYTHONOPTIMIZE", None)


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_text(logs):
    audit = (logs / "Audit.log").read_text("utf8")
    names = re.findall(r"^#print axioms (\S+)", (NEW / "Audit.lean").read_text("utf8"), re.M)
    rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit, re.M)
    require(len(names) == len(set(names)) == 27, "Expected 27 distinct audited declarations")
    require(names == [n for n, _ in rows], "Declaration list differs from the audit")
    require("sorryAx" not in audit and "error:" not in audit, "Invalid audit log")
    for name, deps in rows:
        require({a.strip() for a in deps.split(",")} <= AXIOMS, "Axiom list for " + name)
        require("@" + name.rsplit(".", 1)[1] + " :" in audit, "Missing type for " + name)
    history = (logs / "build.log").read_text("utf8")
    for module in PROJECT:
        require(re.search(re.escape(module) + r"\.lean\s+exit 0\b", history),
                "No successful build record for " + module)
    replay = (logs / "replay.log").read_text("utf8")
    require("Loaded 84 local modules." in replay and "Lean kernel replay passed." in replay
            and "No theorem excluded." in replay, "Incomplete kernel replay")
    print("PASS measurement audit (27 declarations) and kernel replay record", flush=True)


def sources():
    old = json.loads((MAIN / "evidence/build_manifest.json").read_text("utf8"))["modules"]
    modules = META["modules"]
    require(len(modules) == 73, "Expected 73 inherited modules")
    for name, row in modules.items():
        require(sha(MAIN / (name + ".lean")) == row["source_sha256"], "Source changed " + name)
        require(all(old[name][k] == v for k, v in row.items()), "Baseline mismatch " + name)
    visited = set()
    for name in PROJECT:
        data = (NEW / (name + ".lean")).read_text("utf8")
        require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:axiom|constant)\s",
                              data, re.M), "Unexpected declaration in " + name)
        for dep in re.findall(r"^import\s+(\S+)", data, re.M):
            require(dep in modules or dep in visited, "Missing dependency " + dep)
        visited.add(name)


def published():
    for row in (ROOT / "SHA256SUMS").read_text("utf8").splitlines():
        digest, item = row.split("  ", 1)
        path = (ROOT / item).resolve()
        require(path.is_relative_to(ROOT) and path.is_file() and sha(path) == digest, "Digest mismatch " + item)
    print("PASS package SHA-256 checks", flush=True)


def compile_measurement(lean, mathlib, cache, timeout):
    require((mathlib / "lean-toolchain").read_text("utf8").strip()
            == (NEW / "lean-toolchain").read_text("utf8").strip(), "Wrong mathlib toolchain")
    require((mathlib / ".lake/build/lib/lean/Mathlib").is_dir(), "Supply a built mathlib tree")
    version = subprocess.check_output([lean, "--version"], cwd=NEW).decode("utf8").strip()
    require("version 4.33.1," in version, "Expected Lean 4.33.1")
    if cache:
        for n, row in META["modules"].items():
            require(sha(cache / (n + ".olean")) == row["olean_sha256"], "Object mismatch " + n)
    else:
        cache = MAIN / "_build/build"
    lib = Path(".lake/build/lib/lean")
    paths = [OBJECTS, cache, mathlib / lib]
    paths += [f / lib for f in (mathlib / ".lake/packages").iterdir() if f.is_dir()]
    env = dict(LANG, LEAN_PATH=os.pathsep.join(map(str, paths)))
    OBJECTS.mkdir(parents=True, exist_ok=True)
    logs = OUT / "logs"
    logs.mkdir(exist_ok=True)
    summary = logs / "build.log"
    summary.write_text(version + "\nmathlib manifest sha256 " + sha(mathlib / "lake-manifest.json")
                       + "\n73 baseline dependencies\n", "utf8")
    for n in PROJECT:
        args = ["-j4", "-o", "_build/build/" + n + ".olean", n + ".lean"]
        start = time.monotonic()
        r = subprocess.run([lean, *args], cwd=NEW, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout)
        (logs / (n + ".log")).write_bytes(r.stdout)
        line = f"lean {' '.join(args)}    exit {r.returncode}    {time.monotonic()-start:.2f}s"
        print(line, flush=True)
        with summary.open("a", encoding="utf8") as f:
            print(line, file=f)
        require(r.returncode == 0, r.stdout.decode("utf8", "replace")[-2000:])
    replay = subprocess.run([lean, "--run", "../../Replay.lean", *META["modules"], *PROJECT],
                            cwd=NEW, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout)
    (logs / "replay.log").write_bytes(replay.stdout)
    print(replay.stdout.decode("utf8", "replace"), flush=True)
    require(replay.returncode == 0, "Lean kernel replay failed")
    check_text(logs)
    current = (logs / "Audit.log").read_text("utf8")
    bundled = (NEW / "evidence/Audit.log").read_text("utf8")
    require(current.split() == bundled.split(), "Types or axiom reports differ from bundled evidence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=os.environ.get("MATHLIB_DIR"))
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--timeout", type=int, default=1500)
    parser.add_argument("--force", action="store_true", help="Rebuild inherited modules too")
    parser.add_argument("--measurement-only", action="store_true", help="Only the measurement project and its dependencies")
    parser.add_argument("--cache", type=Path, help="Use the exact recorded baseline Lean objects with --measurement-only")
    phase = parser.add_mutually_exclusive_group()
    phase.add_argument("--published", action="store_true", help="Inspect the included evidence without running Lean")
    phase.add_argument("--replication-only", action="store_true", help="Run only the rational examples")
    phase.add_argument("--lean-only", action="store_true", help="Build Lean proofs and replay without running examples")
    a = parser.parse_args()
    compile_lean = not (a.published or a.replication_only)
    if compile_lean and not a.mathlib:
        parser.error("Supply --mathlib PATH or set MATHLIB_DIR")
    if a.cache and (not compile_lean or not a.measurement_only or a.force):
        parser.error("--cache requires --measurement-only and a build without --force")
    if a.force and not compile_lean:
        parser.error("--force requires a build")
    lean = str(Path(a.lean).resolve()) if Path(a.lean).is_file() else a.lean
    flags = []
    if a.published:
        published()
    if not a.replication_only:
        sources()
    if compile_lean:
        flags = ["--mathlib", str(a.mathlib.resolve()), "--lean", lean, "--timeout", str(a.timeout)]
        if a.force:
            flags.append("--force")
    if not a.measurement_only:
        baseline = [*flags]
        if a.published:
            baseline.append("--published")
        if a.replication_only:
            baseline.append("--replication-only")
        if a.lean_only:
            baseline.append("--lean-only")
        subprocess.run([sys.executable, "-B", "build.py", *baseline], cwd=BASE, env=LANG, check=True)
    elif compile_lean and not a.cache:
        subprocess.run([sys.executable, "-B", "build.py", "MSSDirectVotes", "MSSRawFour", "MSSDirectFour", *flags],
                       cwd=MAIN, env=LANG, check=True)
    if compile_lean:
        compile_measurement(lean, a.mathlib.resolve(), a.cache.resolve() if a.cache else None, a.timeout)
    elif a.published:
        check_text(NEW / "evidence")
    if not a.lean_only:
        actual = subprocess.check_output([sys.executable, "-B", "measurement_checks.py"],
                                         cwd=ROOT / "replication", env=LANG)
        require(actual.decode("utf8").replace("\r\n", "\n") ==
                (ROOT / "replication/measurement_checks.txt").read_text("utf8"), "Measurement example mismatch")
        print("MATCH measurement_checks.py")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
