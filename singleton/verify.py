"""Check source closure, dependency hashes, and audited declarations."""
import hashlib
import json
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
published = sys.argv[1:] == ["--published"]
d = root / ("evidence" if published else "_build")
manifest = json.loads((d/"build_manifest.json").read_text("utf8"))
modules = manifest["modules"]
logs, names = [], []
def check(ok, error):
    if not ok:
        raise SystemExit(error)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

check({p.relative_to(root).as_posix() for p in root.rglob("*.lean")} ==
      {x.replace(".", "/")+".lean" for x in modules}, "Source list mismatch")
for x, rec in sorted(modules.items()):
    rel = x.replace(".", "/")
    src = root/(rel+".lean")
    check(digest(src) == rec["source_sha256"], x+" source hash mismatch")
    s = src.read_text("utf8")
    check(not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(axiom|constant)\s", s, re.M), x+" proof token")
    deps = {a: modules[a]["olean_sha256"] for a in re.findall(
        r"^(?:public\s+)?import\s+((?:MSS|Kodd\.|JetLegacy\.)[\w.]+)",s,re.M)}
    check(deps == rec["dependencies"], x+" dependencies mismatch")
    if not published:
        check(digest(d/"build"/(rel+".olean")) == rec["olean_sha256"], x+" object mismatch")
        log = (d/"logs"/(x+".log")).read_text("utf8")
        check("sorryAx" not in log and "error:" not in log, x+" failed log")
        if x.startswith("MSS"):
            logs.append("## "+x+"\n"+re.sub(r"(?m)^.*?[/\\](MSS\w+\.lean:\d+:)",r"\1",log))
    if x.startswith("MSS"):
        names.extend(re.findall(r"^#print axioms ([\w.]+)",s,re.M))
types = d/"types.txt"
if not published:
    types.write_text("\n".join(logs),"utf8",newline="\n")
t = types.read_text("utf8")
check("sorryAx" not in t and "error:" not in t, "Audit log failure")
for root in ('MSS.Singleton.pathRealMinimum','MSS.Singleton.pathSubfieldMinimum'):
    check(root in names and root+': project proof dependency checks passed' in t, root+' missing dependency audit')
for extra in ('MSS.Five.sixExact','MSS.Five.singletonFree'):
    check(extra in names, extra+' missing')
for name in names:
    check(re.search("'"+re.escape(name)+r"' depends on axioms: \[propext, Classical.choice, Quot.sound\]",t), name+" axiom check failed")
print(manifest["lean_version"])
print(len(modules),"modules,",len(names),"audits,",sum(m["warnings"] for m in modules.values()),"compiler warnings")
print("Source and dependency hashes checked. Audited axioms: propext, Classical.choice, Quot.sound.")
print("Published evidence checked without recompilation." if published else "Local object hashes and compiler logs checked.")
