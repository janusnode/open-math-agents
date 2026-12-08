#!/usr/bin/env python3
"""Strict one-worker kernel checks for generated numeric patch data."""

from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / '.oma/formal-conjectures/lake-manifest.json').exists())
WORK = REPO.parent
FORMAL = REPO / '.oma/formal-conjectures'
THEORY = HERE.parent / 'theory'
LEAN = WORK / '.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

assert 'version 4.33.1,' in subprocess.check_output([str(LEAN), '--version'], text=True)
assert subprocess.check_output(['git', '-C', str(FORMAL), 'rev-parse', 'HEAD'], text=True).strip() == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git', '-C', str(FORMAL / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip() == '0df444a360eaa60ab8c11dca51a86af692955474'
manifest = json.loads((HERE / 'NUMERIC-DATA-MANIFEST.json').read_text())
parts = manifest['parts']
build = HERE / 'build'
build.mkdir(exist_ok=True)
libraries = sorted((FORMAL / '.lake/packages').glob('*/.lake/build/lib/lean'))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, THEORY / 'build', *libraries, FORMAL / '.lake/build/lib/lean', LEAN.parent.parent / 'lib/lean'])))
records = []
for row in parts:
    name = row['module']
    source = Path(row['path'])
    assert sha(source) == row['sha256']
    dependencies = []
    for imported in row['imports']:
        dependency = next((d / (imported + '.olean') for d in [build, THEORY / 'build'] if (d / (imported + '.olean')).exists()), None)
        assert dependency is not None, imported
        dependencies.append({'module': imported, 'path': str(dependency), 'sha256': sha(dependency)})
    output = build / (name + '.olean')
    logpath = build / (name + '.log')
    stamp = build / (name + '.check.json')
    key = {'source_sha256': sha(source), 'dependency_outputs': dependencies}
    old = json.loads(stamp.read_text()) if stamp.exists() else {}
    if old.get('exit_code') == 0 and all(old.get(k) == v for k, v in key.items()) and output.exists() and old.get('output_sha256') == sha(output):
        records.append(old)
        print(json.dumps({'module': name, 'status': 'reused matching strict receipt', 'seconds': old['seconds']}), flush=True)
        continue
    output.unlink(missing_ok=True)
    start = time.monotonic()
    try:
        run = subprocess.run([str(LEAN), '-DwarningAsError=true', '-R', str(HERE / 'lean'), '-o', str(output), str(source)], cwd=FORMAL, env=env, text=True, capture_output=True, timeout=1200)
        log = run.stdout + run.stderr
        code = run.returncode
        status = 'passed' if code == 0 else 'failed'
    except subprocess.TimeoutExpired as error:
        log = ''.join(x.decode(errors='replace') if isinstance(x, bytes) else x or '' for x in [error.stdout, error.stderr])
        code = None
        status = 'timeout'
    logpath.write_text(log)
    receipt = {'module': name, 'status': status, 'exit_code': code, 'seconds': time.monotonic() - start, **key, 'log_sha256': sha(logpath), 'output_sha256': sha(output) if code == 0 else None}
    stamp.write_text(json.dumps(receipt, indent=2) + '\n')
    records.append(receipt)
    (HERE / 'NUMERIC-DATA-CHECK-RECEIPTS.json').write_text(json.dumps({'status': 'running' if code == 0 else status, 'modules': records}, indent=2) + '\n')
    print(json.dumps(receipt), flush=True)
    if code != 0:
        print(log, flush=True)
        sys.exit(1)
(HERE / 'NUMERIC-DATA-CHECK-RECEIPTS.json').write_text(json.dumps({'status': 'all numeric data modules strictly passed', 'modules': records}, indent=2) + '\n')
manifest['status'] = 'all numeric data modules strictly passed'
manifest['kernel_check_receipt'] = str(HERE / 'NUMERIC-DATA-CHECK-RECEIPTS.json')
manifest['kernel_check_receipt_sha256'] = sha(HERE / 'NUMERIC-DATA-CHECK-RECEIPTS.json')
(HERE / 'NUMERIC-DATA-MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('All numeric catalog and initial classification data passed strict Lean checks.', flush=True)
