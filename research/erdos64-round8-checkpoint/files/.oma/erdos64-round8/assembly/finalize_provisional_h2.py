#!/usr/bin/env python3
"""Apply the checked finite rename map, compact, and lint the H2 candidate."""

from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

from flat_assemble import compact_whitespace, sha
from preflight_tokens import preflight
from selective_names import apply

HERE = Path(__file__).resolve().parent
RUN = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE / 'provisional-cached-fast24'
REPO = HERE.parents[2]
TARGET = 'OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2'
PROBLEM = 'Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H2'
SNAPSHOT = REPO / '.oma/erdos64-round7/client-snapshot'

result = apply(RUN / 'H2Inline.lean', RUN / 'H2Mangled.lean', RUN / 'SELECTIVE-NAMES.json', min_length=8, exclusions={'solution', 'OMA.solution'})
source = compact_whitespace((RUN / 'H2Mangled.lean').read_text())
header = 'import ' + TARGET + '\nimport Mathlib\n'
assert source.startswith(header)
source = header + '/-! Finite certificate construction for the pure theta-two coverage case. -/\n' + source[len(header):]
assert 'theorem OMA.solution:' in source or 'theorem OMA.solution :' in source
final = RUN / 'H2.lean'
final.write_text(source)
size = len(source.encode())
report = {'status': 'complete provisional exact-H2 source generated; whole-file kernel check pending', 'source': str(final), 'source_bytes': size, 'source_sha256': sha(source.encode()), 'headroom_bytes': 524288-size, 'mangled_bytes': result['output_bytes'], 'mangling_bytes_saved': result['bytes_saved'], 'renamed_declarations': len(result['renamed_declarations']), 'skipped_declarations': len(result['skipped_declarations']), 'rank_alias_net_saving_bytes': json.loads((RUN / 'H2Inline.aliases.json').read_text())['bytes_saved'], 'option_scope_overhead_bytes': sum((p['option_transform'] or {}).get('byte_delta', 0) for p in json.loads((RUN / 'H2Assembled.assembly.json').read_text())['parts']), 'query_receipt_sha256': sha((RUN / 'SELECTIVE-NAMES.json').read_bytes()), 'name_mapping_sha256': sha((RUN / 'H2Mangled.names.json').read_bytes()), 'input_packet_sha256': sha((RUN / 'INPUT-PACKET.json').read_bytes())}
(RUN / 'SOURCE-LEDGER.json').write_text(json.dumps(report, indent=2)+'\n')
if size > 524288:
    print(json.dumps(report))
    raise SystemExit(3)
token_receipt = preflight(final, SNAPSHOT / 'tools/lint.py', TARGET)
(RUN / 'TOKEN-PREFLIGHT.json').write_text(json.dumps(token_receipt, indent=2)+'\n')
if not token_receipt['ok']:
    print(json.dumps(token_receipt))
    raise SystemExit(2)
lint_stage = RUN / 'lint-stage'
(lint_stage / 'proofs').mkdir(parents=True, exist_ok=True)
for name in ['reductions', 'statements']:
    link = lint_stage / name
    if not link.exists():
        link.symlink_to(SNAPSHOT / name, target_is_directory=True)
proof = lint_stage / 'proofs' / (PROBLEM + '.lean')
proof.write_text(source)
command = [sys.executable, '-I', str(SNAPSHOT / 'tools/lint.py'), 'proofs/' + PROBLEM + '.lean', str(SNAPSHOT / 'data/catalog.json')]
run = subprocess.run(command, cwd=lint_stage, text=True, capture_output=True)
(RUN / 'CLIENT-LINT.stdout.json').write_text(run.stdout)
(RUN / 'CLIENT-LINT.stderr.log').write_text(run.stderr)
report['token_preflight_passed'] = True
report['client_lint_exit_code'] = run.returncode
report['client_linter_sha256'] = sha((SNAPSHOT / 'tools/lint.py').read_bytes())
report['status'] = 'complete provisional exact-H2 source generated; static client lint passed; whole-file kernel check pending' if run.returncode == 0 else 'client static lint failed'
(RUN / 'SOURCE-LEDGER.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report))
if run.returncode:
    print(run.stdout + run.stderr)
raise SystemExit(run.returncode)
