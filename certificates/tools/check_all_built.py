#!/usr/bin/env python3
"""Kernel-certificate helper: every tracked .lean file (auto-discovered with `git ls-files`,
excluding only files under .lake/) must be built.  Run after `lake build`.

* Files of the library (PeriodicNSContinuation.lean and everything under PeriodicNSContinuation/)
  must have a .olean produced by `lake build`; a missing .olean fails the step.
* Every other .lean file (audit scripts and the like) is elaborated with `lake env lean FILE`;
  a non-zero exit fails the step.
* lakefile.lean is the Lake configuration: Lean cannot elaborate it standalone, and `lake`
  compiles it on every invocation, so the `lake build` that ran before this step built it.
  It is reported as such, not skipped silently.

Exits 1 if any file is unbuilt.  Usage: python3 certificates/tools/check_all_built.py"""
import os, subprocess, sys
LIB_ROOT = 'PeriodicNSContinuation'
OLEAN_DIR = '.lake/build/lib/lean'
files = sorted(f for f in subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
               if not f.startswith('.lake/'))
bad, mods, standalone = [], 0, 0
for f in files:
    if f == 'lakefile.lean':
        print(f'{f}: Lake configuration, compiled by lake itself (lake build above succeeded)')
        continue
    if f == LIB_ROOT + '.lean' or f.startswith(LIB_ROOT + '/'):
        if os.path.exists(os.path.join(OLEAN_DIR, f[:-5] + '.olean')):
            mods += 1; print(f'{f}: built by lake build (.olean present)')
        else:
            bad.append(f'{f}: UNBUILT (library file without .olean after lake build)')
            print(bad[-1])
        continue
    r = subprocess.run(['lake', 'env', 'lean', f], capture_output=True, text=True)
    if r.returncode == 0:
        standalone += 1; print(f'{f}: elaborated with lake env lean (exit 0)')
    else:
        bad.append(f'{f}: FAILED to elaborate (lake env lean exit {r.returncode})')
        print(bad[-1]); print((r.stdout + r.stderr)[-4000:])
print(f'{len(files)} tracked .lean files: {mods} library modules built, {standalone} standalone files '
      f'elaborated, {len(bad)} unbuilt or failing')
if bad:
    print('ALL-BUILT FAIL'); sys.exit(1)
print('ALL-BUILT PASS: no tracked .lean file is unbuilt')
