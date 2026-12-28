"""Compile local Lean sources in dependency order, recording hashes and logs.

The supplied mathlib is read-only. Project modules are always rebuilt from this
directory, never taken from a mathlib build cache.
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
DEFAULT_MATHLIB = os.environ.get('MATHLIB_DIR')
DEFAULT_LEAN = os.environ.get('LEAN', 'lean')
IMPORT = re.compile(r'^(?:public\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
PAPER_AUDITS = ('MSSRepeatedMenu', 'MSSConvexCriterion', 'MSSQuotientPath')


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    sys.stdout.reconfigure(encoding='utf-8')
    sys.stderr.reconfigure(encoding='utf-8')
    if os.name == 'nt':
        ctypes.windll.kernel32.SetErrorMode(0x0001 | 0x0002 | 0x8000)
    ap = argparse.ArgumentParser()
    ap.add_argument('targets', nargs='*', default=PAPER_AUDITS,
                    help='module names, e.g. Kodd.Matrix (default: all paper audits)')
    ap.add_argument('--mathlib', type=Path, default=DEFAULT_MATHLIB)
    ap.add_argument('--lean', type=Path, default=DEFAULT_LEAN)
    ap.add_argument('--force', action='store_true')
    ap.add_argument('--verbose-cache', action='store_true')
    ap.add_argument('--timeout', type=int, default=1100)
    args = ap.parse_args()
    if args.mathlib is None:
        ap.error("pass --mathlib or set MATHLIB_DIR to a built mathlib checkout")
    args.mathlib = args.mathlib.resolve()
    if not (args.mathlib / '.lake/build/lib/lean/Mathlib').is_dir():
        ap.error("mathlib oleans were not found; build mathlib or fetch its build cache first")
    if args.lean.parent != Path('.'):
        args.lean = args.lean.resolve()
    os.chdir(ROOT)
    output = ROOT / '_build'
    (output / 'build').mkdir(exist_ok=True)
    (output / 'logs').mkdir(exist_ok=True)
    paths = [output / 'build', args.mathlib / '.lake/build/lib/lean']
    paths += [p / '.lake/build/lib/lean' for p in
              sorted((args.mathlib / '.lake/packages').glob('*')) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    version = subprocess.check_output([str(args.lean), '--version'], env=env).decode().strip()
    manifest_file = output / 'build_manifest.json'
    manifest = json.loads(manifest_file.read_text('utf-8')) if manifest_file.exists() else {}
    if manifest.get('lean_version') != version:
        manifest = {'lean_version': version, 'modules': {}}
    entries = manifest['modules']
    order: list[str] = []
    seen: set[str] = set()
    visiting: set[str] = set()
    dependencies: dict[str, list[str]] = {}

    def visit(module: str) -> None:
        if module in seen:
            return
        if module in visiting:
            raise RuntimeError(f'Import cycle at {module}')
        source = ROOT / (module.replace('.', '/') + '.lean')
        if not source.exists():
            raise FileNotFoundError(f'Local project source missing: {source}')
        visiting.add(module)
        deps = [m for m in IMPORT.findall(source.read_text('utf-8-sig'))
                if m.startswith('MSS')]
        dependencies[module] = deps
        for dep in deps:
            visit(dep)
        visiting.remove(module)
        seen.add(module)
        order.append(module)

    for target in args.targets:
        visit(target)
    print(version, flush=True)
    print(f'{len(order)} local modules in dependency closure', flush=True)
    cached = 0
    for idx, module in enumerate(order, 1):
        source = ROOT / (module.replace('.', '/') + '.lean')
        out = output / 'build' / (module.replace('.', '/') + '.olean')
        log = output / 'logs' / (module + '.log')
        key = {'source_sha256': sha(source),
               'dependencies': {d: entries[d]['olean_sha256'] for d in dependencies[module]}}
        old = entries.get(module, {})
        audit_module = module.startswith('Kodd.') and module.endswith('Audit') and module != 'Kodd.LegacyAudit'
        audit_cache_ok = not audit_module or (
            old.get('audited_theorems', 0) > 0 and
            set(old.get('axioms', [])) <= {'propext', 'Classical.choice', 'Quot.sound'})
        if not args.force and audit_cache_ok and all(old.get(k) == v for k, v in key.items()) and out.exists() and old.get('olean_sha256') == sha(out):
            cached += 1
            if args.verbose_cache:
                print(f'[{idx}/{len(order)}] cached {module}', flush=True)
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        command = [str(args.lean), '-DElab.async=false', '-o', str(out), str(source)]
        print(f'[{idx}/{len(order)}] checking {module}', flush=True)
        start = time.monotonic()
        try:
            p = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=args.timeout)
        except subprocess.TimeoutExpired as ex:
            log.write_bytes((ex.stdout or b'') + (ex.stderr or b''))
            print(f'TIMEOUT {module}; see {log}', flush=True)
            return 2
        log.write_bytes(p.stdout + p.stderr)
        text = log.read_text('utf-8', errors='replace')
        if p.returncode:
            print(f'FAILED {module}: exit={p.returncode}\n{text[-18000:]}', flush=True)
            return p.returncode if p.returncode > 0 else 1
        if module.startswith('Kodd.') and module.endswith('Audit') and module != 'Kodd.LegacyAudit':
            allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
            printed = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, flags=re.S)
            found_axioms = {a.strip() for group in printed for a in group.split(',') if a.strip()}
            unexpected = found_axioms - allowed_axioms
            if not printed or unexpected:
                print(f'AXIOM AUDIT FAILED {module}: unexpected={sorted(unexpected)}; see {log}', flush=True)
                return 3
        entries[module] = dict(key, olean_sha256=sha(out),
                               seconds=round(time.monotonic()-start, 2),
                               warnings=text.count('warning:'),
                               command=['lean','-DElab.async=false','-o',out.relative_to(ROOT).as_posix(),source.relative_to(ROOT).as_posix()])
        if module.startswith('Kodd.') and module.endswith('Audit') and module != 'Kodd.LegacyAudit':
            entries[module]['audited_theorems'] = len(printed)
            entries[module]['axioms'] = sorted(found_axioms)
        manifest_file.write_text(json.dumps(manifest, ensure_ascii=False, indent=2), 'utf-8')
        print(f'PASSED {module} ({entries[module]["seconds"]}s)', flush=True)
    print(f'ALL REQUESTED MODULES PASSED ({cached} valid cached modules)', flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

