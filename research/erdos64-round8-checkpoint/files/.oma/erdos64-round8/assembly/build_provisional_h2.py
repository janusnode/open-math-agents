#!/usr/bin/env python3
"""Freeze the selected cached-fast24 inputs and assemble an exact H2 candidate.

All reads from mutable source directories occur during packet creation. Later
transforms use packet copies only. The generated source still needs strict
whole-file kernel and official checking; source generation is not proof credit.
"""

from pathlib import Path
import json
import re
import sys

from flat_assemble import assemble, sha, uncomment
from source_transforms import inline_rank_aliases

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
REPO = ROUND.parents[1]
TARGET = 'OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2'
RUN = HERE / 'provisional-cached-fast24'
ORIGINAL = RUN / 'inputs-original'
PARTS = RUN / 'parts'
for directory in [RUN, ORIGINAL, PARTS]:
    directory.mkdir(exist_ok=True)
if (RUN / 'INPUT-PACKET.json').exists():
    raise SystemExit('input packet already exists; refusing to overwrite frozen inputs')

packet = []
ordered = []
cuts = []


def freeze(module, source, expected=None):
    data = source.read_bytes()
    if expected and sha(data) != expected:
        raise ValueError(f'source changed from selected manifest: {source}')
    path = ORIGINAL / (module + '.lean')
    path.write_bytes(data)
    packet.append({'module': module, 'source': str(source.resolve()), 'packet_path': str(path), 'bytes': len(data), 'sha256': sha(data)})
    return data.decode()


def emit(module, source, provides=None):
    path = PARTS / (module + '.lean')
    path.write_text(source)
    ordered.append({'module': module, 'path': str(path), 'bytes': len(source.encode()), 'sha256': sha(source.encode()), **({'provides': provides} if provides else {})})


def declaration(source, name):
    match = re.search(r'(?m)^(?:def|abbrev|theorem|lemma) ' + re.escape(name) + r'\b', source)
    if not match:
        raise ValueError(f'missing declaration {name}')
    end = re.search(r'(?m)^(?:def|abbrev|theorem|lemma|#|end|namespace)\b', source[match.end():])
    stop = match.end() + end.start() if end else len(source)
    return source[match.start():stop].rstrip() + '\n'


family_path = ROUND / 'encoding/CACHED-FAST24-FAMILY.json'
family = json.loads(family_path.read_text())
(RUN / family_path.name).write_bytes(family_path.read_bytes())
core_manifest_path = ROUND / 'theory/optimization/R8ArcPruneLiteralTheory.manifest.json'
core_manifest = json.loads(core_manifest_path.read_text())
(RUN / core_manifest_path.name).write_bytes(core_manifest_path.read_bytes())
core_name = 'R8ArcPruneLiteralTheory'
core = freeze(core_name, ROUND / 'theory/optimization' / (core_name + '.lean'), core_manifest['source_sha256'])
emit(core_name, core, [p['module'] for p in core_manifest['parts']])
for name in ['FullTurnRawCatalog', 'InitialThetaTwoClassificationData']:
    emit(name, freeze(name, HERE / 'lean' / (name + '.lean')))

# Explicit, requested dead-source cuts. All selected declarations are copied
# verbatim from frozen inputs, with only import/namespace wrappers supplied here.
hint = freeze('PackedHintCore', ROUND / 'packed/PackedHintCore.lean')
selected = 'import R8ArcPruneLiteralTheory\nnamespace FullTurnCertificate\n' + declaration(hint, 'packedRanks') + 'end FullTurnCertificate\n'
emit('PackedHintCore', selected)
cuts.append({'module': 'PackedHintCore', 'kept': ['packedRanks'], 'input_bytes': len(hint.encode()), 'selected_bytes': len(selected.encode())})
pool = freeze('PooledSixCore', ROUND / 'packed/PooledSixCore.lean')
selected = 'import R8ArcPruneLiteralTheory\nnamespace FullTurnCertificate\n' + declaration(pool, 'sixWord') + declaration(pool, 'unpackIds') + 'end FullTurnCertificate\n'
emit('PooledSixCore', selected)
cuts.append({'module': 'PooledSixCore', 'kept': ['sixWord', 'unpackIds'], 'input_bytes': len(pool.encode()), 'selected_bytes': len(selected.encode())})
emit('DerivedRankHop', freeze('DerivedRankHop', ROUND / 'packed/DerivedRankHop.lean'))
for i in range(22):
    name = f'RankInputs{i}'
    emit(name, freeze(name, ROUND / 'packed' / (name + '.lean')))

fast_cycle = freeze('FastCycle', ROUND / 'theory/optimization/FastCycle.lean')
fast_cycle = fast_cycle[:fast_cycle.index('theorem fastCycle_sound')]
a = fast_cycle.index('def fastCycle ')
b = fast_cycle.index('theorem fastClosedChain_sound', a)
fast_cycle = fast_cycle[:a] + fast_cycle[b:] + 'end FullTurnCertificate\n'
emit('FastCycle', fast_cycle)
cuts.append({'module': 'FastCycle', 'kept': ['fastClosedChain', 'fastClosedChain_sound', 'cycleValid_of_closed_chain'], 'selected_bytes': len(fast_cycle.encode())})
for name, folder in [('EdgeBitCache', 'packed'), ('FastCycleBits', 'theory/optimization'), ('WitnessCache', 'theory/optimization'), ('FastCompatible', 'theory/optimization'), ('PackedWordLeaf', 'packed'), ('PackedWordCachedSound', 'packed'), ('EdgeBitSubset', 'packed')]:
    emit(name, freeze(name, ROUND / folder / (name + '.lean')))
cached = freeze('CachedWordCore', ROUND / 'packed/CachedWordCore.lean')
cached = cached.replace('import WordFoldCore\n', 'import FastCycleBits\n', 1)
emit('CachedWordCore', cached)
cuts.append({'module': 'CachedWordCore', 'import_replacement': ['WordFoldCore', 'FastCycleBits'], 'reason': 'direct wrapper uses no WordFoldCore declarations'})
emit('FastCachedCore', freeze('FastCachedCore', ROUND / 'packed/FastCachedCore.lean'))
for i in range(22):
    name = f'PoolInputs{i}'
    emit(name, freeze(name, ROUND / 'packed' / (name + '.lean')))
generic = family['generic_core']
emit(generic['module'], freeze(generic['module'], Path(generic['path']), generic['sha256']))
by_stage = {row['stage']: row for row in family['stages']}
for i in range(22):
    if i in by_stage:
        row = by_stage[i]
        emit(row['module'], freeze(row['module'], Path(row['path']), row['sha256']), [f'Raw{i}ChunkedTransition'])
        alias_name = f'Raw{i}Transition'
        emit(alias_name, freeze(alias_name, REPO / '.oma/erdos64-round7/closure' / (alias_name + '.lean')))
    else:
        name = f'FastStage{i}'
        emit(name, freeze(name, ROUND / 'packed' / (name + '.lean')), [f'Raw{i}Transition'])
for name in ['InitialThetaTwoClassification', 'FullTurnRawCatalogueOrder', 'FullTurnThetaTwoComposition', 'FullTurnCheckedStages', 'FullTurnPureThetaTwo']:
    emit(name, freeze(name, ROUND / 'theory/composition' / (name + '.lean')))
final = f'theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H2 := FullTurnCertificate.pure_theta_two_coverage_statement\n'
emit('ExactH2Binder', final)
input_manifest = {'status': 'frozen selected inputs; generated candidate requires strict whole-file checking', 'target_import': TARGET, 'source_files': packet, 'source_cuts': cuts, 'family_sha256': sha(family_path.read_bytes()), 'core_manifest_sha256': sha(core_manifest_path.read_bytes()), 'ordered_parts': ordered}
(RUN / 'INPUT-PACKET.json').write_text(json.dumps(input_manifest, indent=2)+'\n')
(RUN / 'PARTS.json').write_text(json.dumps(ordered, indent=2)+'\n')
source, assembly = assemble(ordered, [TARGET, 'Mathlib'], scope_options='proofs')
(RUN / 'H2Assembled.lean').write_text(source)
(RUN / 'H2Assembled.assembly.json').write_text(json.dumps(assembly, indent=2)+'\n')
inline, aliases = inline_rank_aliases(source)
(RUN / 'H2Inline.lean').write_text(inline)
(RUN / 'H2Inline.aliases.json').write_text(json.dumps(aliases, indent=2)+'\n')
print(json.dumps({'status': input_manifest['status'], 'packet': str(RUN / 'INPUT-PACKET.json'), 'parts': len(ordered), 'assembled_bytes': len(source.encode()), 'rank_alias_inlined_bytes': len(inline.encode()), 'alias_net_saving_bytes': len(source.encode())-len(inline.encode()), 'scope_option_overhead_bytes': sum((p['option_transform'] or {}).get('byte_delta', 0) for p in assembly['parts'])}))
