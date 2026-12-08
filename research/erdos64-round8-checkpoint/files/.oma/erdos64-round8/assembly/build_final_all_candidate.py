#!/usr/bin/env python3
"""Integrate already-proved candidate-parity equality into the frozen packet.

This is a fresh source candidate, with no inherited whole-file proof credit.
The original Run24-v2 source and receipts are preserved unchanged.
"""
from pathlib import Path
import json
from flat_assemble import assemble, sha
from source_transforms import inline_rank_aliases

HERE = Path(__file__).resolve().parent
R = HERE.parent
OLD = HERE / 'provisional-cached-run24-v2'
RUN = HERE / 'final-candidate-parity-all'
TARGET = 'OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2'
assert not RUN.exists(), 'Never overwrite a frozen candidate'
(RUN / 'inputs-original').mkdir(parents=True)
(RUN / 'parts').mkdir()
original = json.loads((OLD / 'PARTS.json').read_text())
parts = []
packet = []

def add(module, source, provides=()):
    data = Path(source).read_bytes()
    selected = RUN / 'parts' / (module + '.lean')
    selected.write_bytes(data)
    readable = RUN / 'inputs-original' / selected.name
    readable.write_bytes(data)
    row = dict(module=module, path=str(selected), bytes=len(data), sha256=sha(data))
    if provides:
        row['provides'] = list(provides)
    parts.append(row)
    packet.append(dict(module=module, source=str(source), packet_path=str(readable), bytes=len(data), sha256=sha(data)))

for old in original:
    name = old['module']
    if name == 'PackedHybridRunCore':
        for helper in ['SupportBitsCompatible', 'ParityPrune', 'CandidateParity']:
            add(helper, R / 'theory/optimization' / (helper + '.lean'))
        add('CandidateParityCachedCore', R / 'final-integration/CandidateParityCachedCore.lean', ['ParityCachedCore'])
        add('PackedHybridCandidateRunCore', R / 'final-integration/PackedHybridCandidateRunCore.lean',
            ['PackedHybridRunCore', 'PackedHybridParityRunCore'])
    elif name.startswith('FastStage'):
        stage = int(name[len('FastStage'):])
        add(f'CandidateStage{stage}', R / f'final-integration/CandidateStage{stage}.lean', old.get('provides', []))
    elif name.startswith('Raw') and name.endswith('CachedRun24Whole'):
        stage = int(name[3:name.index('Cached')])
        add(f'Raw{stage}CandidateCachedRun24Whole',
            R / f'final-integration/Raw{stage}CandidateCachedRun24Whole.lean',
            old.get('provides', []))
    else:
        p = Path(old['path'])
        assert sha(p.read_bytes()) == old['sha256']
        add(name, p, old.get('provides', []))

manifest = dict(status='final mechanical parity integration; fresh full official check required',
    target_import=TARGET, inherited_packet=str(OLD / 'INPUT-PACKET.json'),
    inherited_packet_sha256=sha((OLD / 'INPUT-PACKET.json').read_bytes()),
    source_files=packet, ordered_parts=parts)
(RUN / 'INPUT-PACKET.json').write_text(json.dumps(manifest, indent=2)+'\n')
(RUN / 'PARTS.json').write_text(json.dumps(parts, indent=2)+'\n')
source, receipt = assemble(parts, [TARGET, 'Mathlib'], scope_options='ground')
(RUN / 'H2Assembled.lean').write_text(source)
(RUN / 'H2Assembled.assembly.json').write_text(json.dumps(receipt, indent=2)+'\n')
inline, aliases = inline_rank_aliases(source)
(RUN / 'H2Inline.lean').write_text(inline)
(RUN / 'H2Inline.aliases.json').write_text(json.dumps(aliases, indent=2)+'\n')
print(json.dumps(dict(assembled_bytes=len(source.encode()), inline_bytes=len(inline.encode()),
    parts=len(parts), status=manifest['status'])))
