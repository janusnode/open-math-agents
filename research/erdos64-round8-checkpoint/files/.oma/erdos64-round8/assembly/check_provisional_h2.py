#!/usr/bin/env python3
"""Bounded strict native/profile diagnostic for the complete frozen H2 source."""

from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
RUN = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE / 'provisional-cached-fast24'
REPO = HERE.parents[2]
FORMAL = REPO / '.oma/formal-conjectures'
ISOLATED = REPO / '.oma/erdos64-round4/client-snapshot/.oma/formal-conjectures/.lake/build/lib/lean'
LEAN = REPO.parent / '.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
TARGET = 'OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H2'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
source = RUN / 'H2.lean'
ledger = json.loads((RUN / 'SOURCE-LEDGER.json').read_text())
assert ledger['source_sha256'] == sha(source)
assert ledger.get('client_lint_exit_code') == 0
assert source.stat().st_size <= 524288
assert 'version 4.33.1,' in subprocess.check_output([str(LEAN), '--version'], text=True)
assert subprocess.check_output(['git', '-C', str(FORMAL), 'rev-parse', 'HEAD'], text=True).strip() == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git', '-C', str(FORMAL / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip() == '0df444a360eaa60ab8c11dca51a86af692955474'
scratch = RUN / 'H2NativeCheck.lean'
scratch.write_text(source.read_text() + '\nexample : _root_.' + TARGET + ' := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n')
build = RUN / 'build'
build.mkdir(exist_ok=True)
output = build / 'H2NativeCheck.olean'
output.unlink(missing_ok=True)
libraries = sorted((FORMAL / '.lake/packages').glob('*/.lake/build/lib/lean'))
paths = [ISOLATED, *libraries, FORMAL / '.lake/build/lib/lean', LEAN.parent.parent / 'lib/lean']
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
command = [str(LEAN), '--json', '--profile', '-DwarningAsError=true', '-R', str(RUN), '-o', str(output), str(scratch)]
stdout = build / 'H2NativeCheck.stdout.log'
stderr = build / 'H2NativeCheck.stderr.log'
start = time.monotonic()
receipt = {'status': 'strict whole-file native profile diagnostic running', 'limit_seconds': 1800, 'source': str(source), 'source_bytes': source.stat().st_size, 'source_sha256': sha(source), 'scratch_sha256': sha(scratch), 'command': command, 'LEAN_PATH': env['LEAN_PATH'], 'stdout': str(stdout), 'stderr': str(stderr), 'input_packet_sha256': sha(RUN / 'INPUT-PACKET.json'), 'source_ledger_sha256': sha(RUN / 'SOURCE-LEDGER.json')}
(RUN / 'NATIVE-PROFILE-RECEIPT.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt), flush=True)
with stdout.open('wb') as out, stderr.open('wb') as err:
    process = subprocess.Popen(command, cwd=FORMAL, env=env, stdout=out, stderr=err)
    receipt['native_pid'] = process.pid
    receipt['driver_pid'] = os.getpid()
    (RUN / 'NATIVE-PROFILE-RECEIPT.json').write_text(json.dumps(receipt, indent=2)+'\n')
    try:
        code = process.wait(timeout=1800)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()
        code = 124
message_text = []
for line in stdout.read_text(errors='replace').splitlines():
    try:
        message = json.loads(line)
        message_text.append(message.get('data', '') if isinstance(message, dict) else line)
    except json.JSONDecodeError:
        message_text.append(line)
axiom_match = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", '\n'.join(message_text))
axioms = [a.strip() for a in axiom_match.group(1).split(',') if a.strip()] if axiom_match else None
axiom_ok = axioms is not None and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
if code == 0 and not axiom_ok:
    code = 2
receipt.update({'status': 'strict whole-file native kernel and standard-axiom checks passed' if code == 0 else 'diagnostic timeout' if code == 124 else 'strict whole-file native kernel or axiom check failed', 'exit_code': code, 'seconds': time.monotonic()-start, 'reported_axioms': axioms, 'standard_axiom_audit_passed': axiom_ok, 'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr), 'output_sha256': sha(output) if code == 0 else None, 'peak_rss_bytes': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * (1 if sys.platform == 'darwin' else 1024)})
(RUN / 'NATIVE-PROFILE-RECEIPT.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt), flush=True)
if code:
    print(stdout.read_text(errors='replace')[-6000:] + stderr.read_text(errors='replace')[-6000:], flush=True)
raise SystemExit(code)
