#!/usr/bin/env python3
"""Assemble the current Arc variant for exact size accounting, not a verdict."""

from pathlib import Path
import json

from flat_assemble import assemble, compact_whitespace, sha
from source_transforms import inline_rank_aliases

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
THEORY = ROUND / 'theory'
parts = []


def add(module, path, provides=None):
    data = path.read_bytes()
    parts.append({'module': module, 'path': str(path), 'bytes': len(data), 'sha256': sha(data), **({'provides': provides} if provides else {})})


manifest = json.loads((THEORY / 'SOURCE-MANIFEST.json').read_text())
for name in manifest['core_order']:
    add(name, THEORY / 'lean' / (name + '.lean'))
for name in ['FullTurnRawCatalog', 'InitialThetaTwoClassificationData']:
    add(name, HERE / 'lean' / (name + '.lean'))
for name in ['PackedHintCore', 'DerivedRankHop']:
    add(name, ROUND / 'packed' / (name + '.lean'))
for i in range(22):
    name = f'RankInputs{i}'
    add(name, ROUND / 'packed' / (name + '.lean'))
add('PooledSixCore', ROUND / 'packed/PooledSixCore.lean')
add('ArcPrune', THEORY / 'optimization/ArcPrune.lean')
add('ArcSixCore', ROUND / 'packed/ArcSixCore.lean')
add('PackedSixHybrid', ROUND / 'encoding/PackedSixHybrid.lean')
for i in range(22):
    name = f'Raw{i}ArcWhole' if i in [14, 18, 19, 20, 21] else f'ArcStage{i}'
    folder = 'encoding' if i in [14, 18, 19, 20, 21] else 'packed'
    add(name, ROUND / folder / (name + '.lean'), [f'Raw{i}Transition'])
for name in ['InitialThetaTwoClassification', 'FullTurnRawCatalogueOrder', 'FullTurnThetaTwoComposition', 'FullTurnCheckedStages', 'FullTurnPureThetaTwo']:
    add(name, THEORY / 'composition' / (name + '.lean'))
(HERE / 'CURRENT-ARC-PREVIEW-PARTS.json').write_text(json.dumps(parts, indent=2)+'\n')
source, receipt = assemble(parts, ['Mathlib'], scope_options='proofs')
(HERE / 'CurrentArcPreview.lean').write_text(source)
(HERE / 'CurrentArcPreview.assembly.json').write_text(json.dumps(receipt, indent=2)+'\n')
inline, aliases = inline_rank_aliases(source)
(HERE / 'CurrentArcPreviewInline.lean').write_text(inline)
(HERE / 'CurrentArcPreviewInline.aliases.json').write_text(json.dumps(aliases, indent=2)+'\n')
compact = compact_whitespace(inline)
(HERE / 'CurrentArcPreviewInlineCompact.lean').write_text(compact)
report = {'status': 'source preview only; variant not frozen and final exact-target binder absent; kernel checking required', 'parts': len(parts), 'assembled_bytes': len(source.encode()), 'rank_alias_inlined_bytes': len(inline.encode()), 'rank_alias_net_saving_bytes': len(source.encode())-len(inline.encode()), 'punctuation_compacted_bytes': len(compact.encode()), 'punctuation_compaction_saving_bytes': len(inline.encode())-len(compact.encode()), 'headroom_before_mangling_bytes': 524288-len(compact.encode()), 'inline_source_sha256': sha(inline.encode()), 'per_part_group_bytes': {folder: sum(p['assembled_bytes'] for p in receipt['parts'] if '/' + folder + '/' in p['path']) for folder in ['theory', 'assembly', 'packed', 'encoding']}, 'scope_option_overhead_bytes': sum((p['option_transform'] or {}).get('byte_delta', 0) for p in receipt['parts'])}
(HERE / 'CURRENT-ARC-PREVIEW-SIZE.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report))
