#!/usr/bin/env python3
"""Freeze only the Run24 family replacement atop the previous frozen packet."""

from pathlib import Path
import json
import shutil
import sys

from flat_assemble import assemble, sha
from source_transforms import inline_rank_aliases

HERE = Path(__file__).resolve().parent
OLD = HERE / 'provisional-cached-fast24'
RUN = HERE / (sys.argv[1] if len(sys.argv) > 1 else 'provisional-cached-run24')
FAMILY_PATH = HERE.parent / 'encoding/CACHED-RUN24-FAMILY.json'
TARGET = 'OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2'
if RUN.exists():
    raise SystemExit('Run24 candidate directory already exists; refusing to overwrite frozen packet')
(RUN / 'inputs-original').mkdir(parents=True)
(RUN / 'parts').mkdir()
family = json.loads(FAMILY_PATH.read_text())
(RUN / FAMILY_PATH.name).write_bytes(FAMILY_PATH.read_bytes())
old_family = json.loads((OLD / 'CACHED-FAST24-FAMILY.json').read_text())
old_packet = json.loads((OLD / 'INPUT-PACKET.json').read_text())
old_parts = json.loads((OLD / 'PARTS.json').read_text())
old_sources = {p['module']: p for p in old_packet['source_files']}
new_stages = {p['stage']: p for p in family['stages']}
replacements = {p['module']: new_stages[p['stage']] for p in old_family['stages']}
replacements[old_family['generic_core']['module']] = family['generic_core']
packet = []
parts = []
for old in old_parts:
    replacement = replacements.get(old['module'])
    if replacement:
        module = replacement['module']
        working = Path(replacement['path'])
        data = working.read_bytes()
        assert sha(data) == replacement['sha256']
        original = RUN / 'inputs-original' / (module + '.lean')
        original.write_bytes(data)
        selected = data
        packet.append({'module': module, 'source': str(working), 'packet_path': str(original), 'bytes': len(data), 'sha256': sha(data)})
    else:
        module = old['module']
        selected = Path(old['path']).read_bytes()
        assert sha(selected) == old['sha256']
        if module in old_sources:
            binding = old_sources[module]
            data = Path(binding['packet_path']).read_bytes()
            assert sha(data) == binding['sha256']
            original = RUN / 'inputs-original' / (module + '.lean')
            original.write_bytes(data)
            packet.append(dict(binding, packet_path=str(original), inherited_frozen_packet_sha256=sha((OLD / 'INPUT-PACKET.json').read_bytes())))
    path = RUN / 'parts' / (module + '.lean')
    path.write_bytes(selected)
    parts.append({'module': module, 'path': str(path), 'bytes': len(selected), 'sha256': sha(selected), **({'provides': old['provides']} if old.get('provides') else {})})
manifest = {'status': 'frozen grouped-Fin Run24 source candidate; strict whole-file proof credit pending', 'target_import': TARGET, 'inherited_packet': str(OLD / 'INPUT-PACKET.json'), 'inherited_packet_sha256': sha((OLD / 'INPUT-PACKET.json').read_bytes()), 'family_sha256': sha(FAMILY_PATH.read_bytes()), 'source_files': packet, 'source_cuts': old_packet['source_cuts'], 'ordered_parts': parts}
(RUN / 'INPUT-PACKET.json').write_text(json.dumps(manifest, indent=2)+'\n')
(RUN / 'PARTS.json').write_text(json.dumps(parts, indent=2)+'\n')
source, receipt = assemble(parts, [TARGET, 'Mathlib'], scope_options='ground')
(RUN / 'H2Assembled.lean').write_text(source)
(RUN / 'H2Assembled.assembly.json').write_text(json.dumps(receipt, indent=2)+'\n')
inline, aliases = inline_rank_aliases(source)
(RUN / 'H2Inline.lean').write_text(inline)
(RUN / 'H2Inline.aliases.json').write_text(json.dumps(aliases, indent=2)+'\n')
print(json.dumps({'status': manifest['status'], 'parts': len(parts), 'assembled_bytes': len(source.encode()), 'inline_bytes': len(inline.encode()), 'option_overhead_bytes': sum((p['option_transform'] or {}).get('byte_delta', 0) for p in receipt['parts'])}))
