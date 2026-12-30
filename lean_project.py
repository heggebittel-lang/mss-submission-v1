"""Lean compilation and dependency checks for the three source directories."""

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

AUDIT = {
    'formalization': 'MSSAuditAll',
    'singleton': 'MSSSingletonAudit',
    'bridge': 'MSSLinkAudit',
}
PARENTS = ('singleton', 'formalization')  # actual LEAN_PATH order
BRIDGE_IMPORTS = {
    'MSSPhysical': 'singleton',
    'MSSUnconditional': 'singleton',
    'MSSFreeOne': 'singleton',
    'MSSSingleton': 'singleton',
    'MSSSignGrid': 'formalization',
    'MSSGraphLabels': 'formalization',
}
IMPORT = re.compile(r'^(?:public\s+)?import\s+([\w.]+)', re.M)
LOCAL = ('MSS', 'Kodd.', 'JetLegacy.')
TOOLCHAIN = 'leanprover/lean4:v4.33.1'
VERSION = 'Lean (version 4.33.1,'
SCHEMA = 3


def check(ok, explanation):
    if not ok:
        raise SystemExit(explanation)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def put(path, text):
    path.write_text(text, encoding='utf-8', newline='\n')


def normalized(data):
    return data.decode('utf-8').replace('\r\n', '\n')


def source(root, name):
    return root / (name.replace('.', '/') + '.lean')


def obj(directory, name):
    return directory / 'build' / (name.replace('.', '/') + '.olean')


def imports(path):
    names = IMPORT.findall(path.read_text('utf-8-sig'))
    for name in names:
        check(name.startswith(LOCAL + ('Mathlib.', 'Lean.', 'Std.', 'Init.'))
              or name in {'Mathlib', 'Lean', 'Std', 'Init'}, f'Unclassified import {name} in {path}')
    return [n for n in names if n.startswith(LOCAL)]


def closure(root, targets):
    deps, visiting, order, external = {}, set(), [], set()

    def visit(name):
        if name in visiting:
            raise SystemExit(f'Import cycle at {name}')
        if name in deps:
            return
        f = source(root, name)
        check(f.is_file(), f'Missing source {f}')
        visiting.add(name)
        deps[name] = imports(f)
        for dep in deps[name]:
            if root.name == 'bridge' and dep in BRIDGE_IMPORTS:
                external.add(dep)
            else:
                visit(dep)
        visiting.remove(name)
        order.append(name)

    for name in targets:
        check(re.fullmatch(r'[A-Za-z]\w*(?:\.\w+)*', name), 'Invalid module name')
        visit(name)
    return order, deps, external


def parent_entries(root, external, directory, version):
    """Validate the actual transitive import paths across the two projects."""
    if not external:
        return {}
    manifests = {}
    for parent in PARENTS:
        d = root.parent / parent / directory
        check((d/'build_manifest.json').is_file(), f'Build {parent} before bridge')
        m = json.loads((d/'build_manifest.json').read_text('utf8'))
        check(m['lean_version'] == version, f'Different Lean version in {parent}')
        manifests[parent] = m['modules']
    checked = {}

    def require(parent, name):
        # A duplicate name in unrelated parts of the projects is harmless.
        # A shadowed import in the bridge closure is not.
        owner = next((p for p in PARENTS if name in manifests[p] or
                      (directory == '_build' and obj(root.parent/p/directory, name).exists())), None)
        check(owner == parent, f'{name} from {parent} would resolve to {owner}')
        if name in checked:
            return
        r = root.parent / parent
        rec = manifests[parent][name]
        f = source(r, name)
        check(sha(f) == rec['source_sha256'], f'Stale source {parent}/{name}')
        if directory == '_build':
            check(sha(obj(r/directory, name)) == rec['olean_sha256'], f'Stale object {parent}/{name}')
            check(not obj(root/directory, name).exists(), f'Bridge shadows {parent}/{name}')
        check(set(imports(f)) == set(rec['dependencies']), f'Import mismatch in {parent}/{name}')
        checked[name] = dict(project=parent, source_sha256=rec['source_sha256'],
                             olean_sha256=rec['olean_sha256'])
        for dep, digest in rec['dependencies'].items():
            require(parent, dep)
            check(checked[dep]['olean_sha256'] == digest, f'Stale dependency {dep} for {name}')

    for name in sorted(external):
        require(BRIDGE_IMPORTS[name], name)
    return checked


def command(root, output, name):
    return ['lean', '-DElab.async=false', '-o', obj(output, name).relative_to(root).as_posix(),
            source(root, name).relative_to(root).as_posix()]


def replay_spec(root, manifest):
    inputs = dict(manifest['parent_modules'])
    inputs.update(manifest['modules'])
    objects = {n: inputs[n]['olean_sha256'] for n in sorted(inputs)}
    digest = hashlib.sha256(json.dumps(objects, sort_keys=True).encode('utf8')).hexdigest()
    return dict(script_sha256=sha(root.parent/'Replay.lean'), objects_sha256=digest,
                command=['lean', '--run', '../Replay.lean', *sorted(inputs)])


def replay(root, manifest, lean, env, timeout, force):
    log = root/'_build'/'replay.log'
    spec = replay_spec(root, manifest)
    if not force and log.exists() and manifest.get('replay') == dict(spec, log_sha256=sha(log)):
        print('Kernel replay evidence matches the current objects.')
        return
    print('Rechecking declarations from compiled Lean objects.')
    r = subprocess.run([lean, *spec['command'][1:]], cwd=root, env=env,
                       capture_output=True, timeout=timeout)
    output = normalized(r.stdout + r.stderr)
    put(log, output)
    print(output, end='')
    check(r.returncode == 0 and 'Lean kernel replay passed.' in output,
          f'Kernel replay failed in {root.name}')
    manifest['replay'] = dict(spec, log_sha256=sha(log))


def build(root):
    sys.stdout.reconfigure(encoding='utf-8', line_buffering=True)
    sys.stderr.reconfigure(encoding='utf-8')
    if os.name == 'nt':
        ctypes.windll.kernel32.SetErrorMode(0x0001 | 0x0002 | 0x8000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*', default=[AUDIT[root.name]])
    parser.add_argument('--mathlib', type=Path, default=os.environ.get('MATHLIB_DIR'))
    parser.add_argument('--lean', type=Path, default=os.environ.get('LEAN', 'lean'))
    parser.add_argument('--force', action='store_true')
    parser.add_argument('--verbose-cache', action='store_true')
    parser.add_argument('--timeout', type=int, default=1500)
    args = parser.parse_args()
    if args.mathlib is None:
        parser.error('Pass --mathlib or set MATHLIB_DIR to a built mathlib checkout.')
    mathlib = args.mathlib.resolve()
    lib = mathlib/'.lake/build/lib/lean'
    check((lib/'Mathlib').is_dir(), 'Missing mathlib build. Fetch the cache or build mathlib.')
    for r in (root, mathlib):
        check((r/'lean-toolchain').read_text('utf-8-sig').strip() == TOOLCHAIN,
              f'Expected {TOOLCHAIN} in {r}')
    lean = str(args.lean.resolve()) if args.lean.parent != Path('.') else str(args.lean)
    output = root / '_build'
    (output/'build').mkdir(parents=True, exist_ok=True)
    (output/'logs').mkdir(parents=True, exist_ok=True)
    order, deps, external = closure(root, args.targets)
    paths = [output/'build']
    if external:
        paths += [root.parent/p/'_build/build' for p in PARENTS]
    paths.append(lib)
    paths += [p/'.lake/build/lib/lean' for p in sorted((mathlib/'.lake/packages').glob('*'))
              if (p/'.lake/build/lib/lean').is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    version = subprocess.check_output([lean, '--version'], cwd=root, env=env).decode().strip()
    check(version.startswith(VERSION), 'Expected Lean 4.33.1')
    parents = parent_entries(root, external, '_build', version)
    meta = dict(schema=SCHEMA, project=root.name, lean_version=version, toolchain=TOOLCHAIN,
                mathlib_manifest_sha256=sha(mathlib/'lake-manifest.json'),
                mathlib_config_sha256=sha(mathlib/'lakefile.lean'), parent_modules=parents)
    file = output/'build_manifest.json'
    manifest = json.loads(file.read_text('utf8')) if file.exists() else {}
    if any(manifest.get(k) != v for k, v in meta.items()):
        manifest = dict(meta, modules={})
    entries = manifest['modules']
    print(version)
    print(f'{root.name}: {len(order)} local modules, {len(parents)} parent modules')
    changed = set()
    for idx, name in enumerate(order, 1):
        src, out = source(root, name), obj(output, name)
        log = output/'logs'/(name+'.log')
        key = dict(source_sha256=sha(src), command=command(root, output, name),
                   dependencies={d: (parents if d in external else entries)[d]['olean_sha256']
                                 for d in deps[name]})
        old = entries.get(name, {})
        if (not args.force and not changed.intersection(deps[name]) and
                all(old.get(k) == v for k, v in key.items()) and
                out.exists() and old.get('olean_sha256') == sha(out) and
                log.exists() and old.get('log_sha256') == sha(log)):
            if args.verbose_cache:
                print(f'[{idx}/{len(order)}] cached {name}')
            continue
        changed.add(name)
        out.parent.mkdir(parents=True, exist_ok=True)
        print(f'[{idx}/{len(order)}] checking {name}')
        start = time.monotonic()
        try:
            p = subprocess.run([lean, *key['command'][1:]], cwd=root, env=env,
                               capture_output=True, timeout=args.timeout)
        except subprocess.TimeoutExpired as ex:
            log.write_bytes((ex.stdout or b'') + (ex.stderr or b''))
            raise SystemExit(f'TIMEOUT {name}. See {log}.')
        text = normalized(p.stdout + p.stderr)
        put(log, text)
        if p.returncode:
            print(text[-16000:])
            raise SystemExit(f'FAILED {name} (exit {p.returncode})')
        entries[name] = dict(key, olean_sha256=sha(out), log_sha256=sha(log),
                             seconds=round(time.monotonic()-start, 2),
                             warnings=text.count('warning:'))
        put(file, json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')
        print(f'PASSED {name} ({entries[name]["seconds"]}s)')
    if AUDIT[root.name] in order:
        manifest['modules'] = {name: entries[name] for name in order}
        replay(root, manifest, lean, env, args.timeout, args.force)
        put(file, json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')
    print(f'ALL REQUESTED MODULES PASSED ({len(changed)} compiled, {len(order)-len(changed)} cached)')
