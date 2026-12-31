"""Compile or inspect the Lean supplement, then compare the replication outputs."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECTS = ('formalization', 'singleton', 'bridge')
CHECKS = ('finite_checks', 'construction_checks', 'design_checks', 'figure_checks')


def check_examples():
    rep = ROOT / 'replication'
    env = dict(os.environ, PYTHONUTF8='1', PYTHONIOENCODING='utf-8')
    env.pop('PYTHONOPTIMIZE', None)
    for name in CHECKS:
        data = subprocess.check_output([sys.executable, '-B', name+'.py'], cwd=rep, env=env)
        actual = data.decode('utf8').replace('\r\n', '\n')
        wanted = (rep/'expected'/(name+'.txt')).read_text('utf8')
        if actual != wanted:
            import difflib
            delta = difflib.unified_diff(wanted.splitlines(True), actual.splitlines(True),
                                         fromfile='expected', tofile='actual')
            raise SystemExit(name+' output mismatch\n'+''.join(delta))
        print('MATCH '+name+'.py', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, help='Built mathlib v4.33.1, or set MATHLIB_DIR')
    parser.add_argument('--lean', type=Path, help='Lean executable, or set LEAN')
    parser.add_argument('--force', action='store_true', help='Recompile all local modules')
    parser.add_argument('--timeout', type=int, default=1500, help='Seconds per Lean module')
    phase = parser.add_mutually_exclusive_group()
    phase.add_argument('--published', action='store_true', help='Inspect the archived evidence without Lean')
    phase.add_argument('--verify-only', action='store_true', help='Inspect existing local objects and logs')
    phase.add_argument('--replication-only', action='store_true', help='Run only the four Python checks')
    parser.add_argument('--lean-only', action='store_true', help='Skip the Python replication checks')
    args = parser.parse_args()
    if args.lean_only and args.replication_only:
        parser.error('Select one of --lean-only and --replication-only')
    if args.force and (args.published or args.verify_only or args.replication_only):
        parser.error('--force requires a Lean build')
    if not args.replication_only:
        flags = ['--timeout', str(args.timeout)]
        lib = args.mathlib or os.environ.get('MATHLIB_DIR')
        if lib:
            flags.extend(['--mathlib', str(Path(lib).resolve())])
        if args.lean:
            flags.extend(['--lean', str(args.lean.resolve() if args.lean.is_file() else args.lean)])
        if args.force:
            flags.append('--force')
        for project in PROJECTS:
            folder = ROOT / project
            if not args.published and not args.verify_only:
                subprocess.run([sys.executable, '-B', 'build.py', *flags], cwd=folder, check=True)
            subprocess.run([sys.executable, '-B', 'verify.py',
                            *(['--published'] if args.published else [])], cwd=folder, check=True)
    if not args.lean_only:
        check_examples()
    print('All requested checks passed.')


if __name__ == '__main__':
    main()
