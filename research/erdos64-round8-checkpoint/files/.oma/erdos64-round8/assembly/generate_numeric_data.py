#!/usr/bin/env python3
"""Create numeric Lean patch data from the frozen R7 source inventory.

Every catalog edge, face and turn is checked against both the original source
constructor and the independent PATCH-CATALOG JSON before output is produced.
Unused raw patch hint strings are intentionally empty.  Initial certificate
strings are preserved exactly as numeric Char.ofNat lists and rechecked in Lean.
"""

from pathlib import Path
import hashlib
import json
import re

from flat_assemble import uncomment

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / '.oma/formal-conjectures/lake-manifest.json').exists())
INVENTORY = REPO / '.oma/erdos64-round7/closure/NATIVE-SOURCE-INVENTORY.json'
CATALOG = REPO / '.oma/erdos64-round6/search-audit/raw-certificates/PATCH-CATALOG.json'
sha = lambda b: hashlib.sha256(b).hexdigest()
inventory = json.loads(INVENTORY.read_text())
rows = {x['module']: x for x in inventory['ordered_modules']}
alphabet = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'


def frozen_source(module):
    row = rows[module]
    path = REPO / row['path']
    data = path.read_bytes()
    assert sha(data) == row['sha256'], module
    assert len(data) == row['bytes'], module
    return data.decode(), {'module': module, 'path': str(path), 'bytes': len(data), 'sha256': sha(data)}


def decode(text):
    return [alphabet.index(c) for c in text if c in alphabet]


def decode_edges(text):
    values = decode(text)
    assert len(values) % 2 == 0
    return [values[i:i+2] for i in range(0, len(values), 2)]


def constructor(n, edges, faces, turn):
    edge_text = '[' + ','.join(f'({u},{v})' for u, v in edges) + ']'
    face_text = '[' + ','.join('[' + ','.join(map(str, face)) + ']' for face in faces) + ']'
    turn_text = '(' + ','.join(map(str, turn)) + ')'
    return f'⟨⟨{n},{edge_text}⟩,{face_text},{turn_text},String.ofList [],String.ofList []⟩'


catalog_source, catalog_binding = frozen_source('FullTurnRawCatalog')
catalog = json.loads(CATALOG.read_text())
pattern = re.compile(r'def rawPatch(\d+) : RawPatchData :=\s*mkRawPatch (\d+) ("[^"\n]*") (\[[^\n]*\]) \((\d+),(\d+),(\d+)\)\s*("[^"\n]*")\s*("[^"\n]*")')
matches = list(pattern.finditer(catalog_source))
assert len(matches) == 22
patches = {p['id']: p for p in catalog['patches']}
records = []
for match in reversed(matches):
    i, n = map(int, match.group(1, 2))
    edges = decode_edges(json.loads(match.group(3)))
    faces = list(map(decode, json.loads(match.group(4))))
    turn = list(map(int, match.group(5, 6, 7)))
    patch = patches[i]
    assert n == patch['vertex_count']
    assert edges == patch['edges'], i
    assert faces == patch['faces'], i
    assert turn == patch['turn'], i
    replacement = f'def rawPatch{i} : RawPatchData :=\n  {constructor(n, edges, faces, turn)}'
    catalog_source = catalog_source[:match.start()] + replacement + catalog_source[match.end():]
    records.append({'id': i, 'vertex_count': n, 'edge_count': len(edges), 'face_count': len(faces), 'turn': turn, 'target_edges_faces_turn_sha256': sha(json.dumps([n, edges, faces, turn], separators=(',', ':')).encode())})

initial_source, initial_binding = frozen_source('InitialThetaTwoClassificationData')
initial_pattern = re.compile(r'def (initialTriple[26]) : RawPatchData :=\s*mkRawPatch (\d+) ("[^"\n]*") (\[[^\n]*\]) \((\d+),(\d+),(\d+)\) "" ""')
initial_matches = list(initial_pattern.finditer(initial_source))
assert len(initial_matches) == 2
initial_records = []
for match in reversed(initial_matches):
    name = match.group(1)
    n = int(match.group(2))
    edges = decode_edges(json.loads(match.group(3)))
    faces = list(map(decode, json.loads(match.group(4))))
    turn = list(map(int, match.group(5, 6, 7)))
    replacement = f'def {name} : RawPatchData :=\n  {constructor(n, edges, faces, turn)}'
    initial_source = initial_source[:match.start()] + replacement + initial_source[match.end():]
    initial_records.append({'declaration': name, 'vertex_count': n, 'edge_count': len(edges), 'face_count': len(faces), 'turn': turn, 'target_edges_faces_turn_sha256': sha(json.dumps([n, edges, faces, turn], separators=(',', ':')).encode())})

streams = []
def replace_string(match):
    text = json.loads(match.group())
    assert all(ord(c) < 128 for c in text)
    streams.append({'length': len(text), 'sha256': sha(text.encode())})
    return 'String.ofList ([' + ','.join(str(ord(c)) for c in text) + '].map Char.ofNat)'
initial_source = re.sub(r'"(?:[^"\\]|\\.)*"', replace_string, initial_source)
assert len(streams) == 3

output_records = []
for module, source in [('FullTurnRawCatalog', catalog_source), ('InitialThetaTwoClassificationData', initial_source)]:
    source = uncomment(source)
    source = re.sub(r'(?m)^#print\b[^\n]*(?:\n|$)', '', source)
    source = re.sub(r'(?m)^ +$', '', source)
    source = re.sub(r'\n\s*\n+', '\n', source).strip() + '\n'
    assert '"' not in source
    assert 'mkRawPatch' not in source
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', source)
    path = HERE / 'lean' / (module + '.lean')
    path.parent.mkdir(exist_ok=True)
    path.write_text(source)
    output_records.append({'module': module, 'path': str(path), 'bytes': len(source.encode()), 'sha256': sha(source.encode()), 'imports': re.findall(r'(?m)^import (\S+)', source)})

manifest = {'status': 'numeric source generated; kernel checks pending', 'inventory_sha256': sha(INVENTORY.read_bytes()), 'catalog_sha256': sha(CATALOG.read_bytes()), 'source_bindings': [catalog_binding, initial_binding], 'parts': output_records, 'catalog_patches': sorted(records, key=lambda p: p['id']), 'initial_patches': initial_records, 'initial_streams': streams, 'preservation': 'All target vertex counts, ordered edges, ordered named faces, and turns match the frozen R7 sources. Raw catalog hint strings are empty. Initial certificate streams retain exact ASCII bytes as numeric Char.ofNat lists.'}
(HERE / 'NUMERIC-DATA-MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(HERE / 'NUMERIC-DATA-PARTS.json').write_text(json.dumps(output_records, indent=2) + '\n')
print(json.dumps({'status': manifest['status'], 'parts': output_records, 'total_bytes': sum(x['bytes'] for x in output_records)}))
