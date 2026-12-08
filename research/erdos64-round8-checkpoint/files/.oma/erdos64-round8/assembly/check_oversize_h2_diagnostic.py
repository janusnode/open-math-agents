#!/usr/bin/env python3
"""OVERSIZE-DIAGNOSTIC-ONLY: local exact-type/kernel/runtime profiling.

This is not the official checker, an eligibility check, or a submission. The
official size gate is unchanged. This frozen source intentionally exceeds it.
"""

from pathlib import Path
import json
import os
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE / 'provisional-cached-fast24'
RUN = BASE / 'OVERSIZE-DIAGNOSTIC-ONLY'
RUN.mkdir(exist_ok=True)
REPO = HERE.parents[2]
FORMAL = REPO / '.oma/formal-conjectures'
ISOLATED = REPO / '.oma/erdos64-round4/client-snapshot/.oma/formal-conjectures/.lake/build/lib/lean'
LEAN = REPO.parent / '.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
from flat_assemble import sha
source = RUN / 'H2.lean'
if source.exists():
    raise SystemExit('oversize diagnostic already frozen; refusing to replace it')
source.write_bytes((BASE / 'H2.lean').read_bytes())
ledger = json.loads((BASE / 'SOURCE-LEDGER.json').read_text())
assert sha(source.read_bytes()) == ledger['source_sha256']
assert source.stat().st_size > 524288
assert 'version 4.33.1,' in subprocess.check_output([str(LEAN), '--version'], text=True)
assert subprocess.check_output(['git', '-C', str(FORMAL), 'rev-parse', 'HEAD'], text=True).strip() == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git', '-C', str(FORMAL / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip() == '0df444a360eaa60ab8c11dca51a86af692955474'
target = 'OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H2'
scratch = RUN / 'H2OversizeDiagnostic.lean'
scratch.write_text(source.read_text() + '\nexample : _root_.' + target + ' := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n')
output = RUN / 'H2OversizeDiagnostic.olean'
stdout = RUN / 'stdout.log'
stderr = RUN / 'stderr.log'
libraries = sorted((FORMAL / '.lake/packages').glob('*/.lake/build/lib/lean'))
paths = [ISOLATED, *libraries, FORMAL / '.lake/build/lib/lean', LEAN.parent.parent / 'lib/lean']
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
command = [str(LEAN), '--profile', '-DwarningAsError=true', '-R', str(RUN), '-o', str(output), str(scratch)]
start = time.monotonic()
receipt_path = RUN / 'RECEIPT.json'
receipt = {'status': 'OVERSIZE-DIAGNOSTIC-ONLY running', 'official_size_gate_passed': False, 'eligible_or_submission_claim': False, 'limit_seconds': 1800, 'source': str(source), 'source_bytes': source.stat().st_size, 'source_sha256': sha(source.read_bytes()), 'scratch_sha256': sha(scratch.read_bytes()), 'input_packet_sha256': sha((BASE / 'INPUT-PACKET.json').read_bytes()), 'source_ledger_sha256': sha((BASE / 'SOURCE-LEDGER.json').read_bytes()), 'command': command, 'LEAN_PATH': env['LEAN_PATH'], 'stdout': str(stdout), 'stderr': str(stderr)}
receipt_path.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt), flush=True)
with stdout.open('wb') as out, stderr.open('wb') as err:
    try:
        run = subprocess.run(command, cwd=FORMAL, env=env, stdout=out, stderr=err, timeout=1800)
        code = run.returncode
    except subprocess.TimeoutExpired:
        code = 124
receipt.update({'status': 'OVERSIZE-DIAGNOSTIC-ONLY kernel pass' if code == 0 else 'OVERSIZE-DIAGNOSTIC-ONLY timeout' if code == 124 else 'OVERSIZE-DIAGNOSTIC-ONLY kernel failure', 'exit_code': code, 'seconds': time.monotonic()-start, 'stdout_sha256': sha(stdout.read_bytes()), 'stderr_sha256': sha(stderr.read_bytes()), 'output_sha256': sha(output.read_bytes()) if code == 0 else None, 'peak_rss_bytes': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * (1 if sys.platform == 'darwin' else 1024)})
receipt_path.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt), flush=True)
if code:
    print(stdout.read_text(errors='replace')[-6000:] + stderr.read_text(errors='replace')[-6000:], flush=True)
raise SystemExit(code)
