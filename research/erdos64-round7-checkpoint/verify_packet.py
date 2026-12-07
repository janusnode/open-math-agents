"""Verify the portable source inventory. This is not a Lean proof checker."""
from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
manifest=json.loads((root/'PACKET-MANIFEST.json').read_text())
expected=set(manifest['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'}
actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and 'rebuild' not in p.relative_to(root).parts}
assert actual==expected,sorted(actual^expected)
for name,item in manifest['files'].items():
    path=root/name;assert not path.is_symlink()
    data=path.read_bytes()
    assert len(data)==item['bytes'] and hashlib.sha256(data).hexdigest()==item['sha256'],name
    assert not re.search(rb'/Users/[A-Za-z0-9_.-]+/|/private/tmp/[A-Za-z0-9_.-]+',data),'Private path: '+name
    assert not re.search(rb'(?i)\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',data),'Token-like content: '+name
source=json.loads((root/'SOURCE-MANIFEST.json').read_text())
for item in source['ordered_modules']:
    assert hashlib.sha256((root/'lean'/(item['module']+'.lean')).read_bytes()).hexdigest()==item['sha256']
receipt=json.loads((root/'CHECK-RECEIPTS.json').read_text())
assert len(receipt['modules'])==len(source['ordered_modules'])
source_map={x['module']:x['sha256'] for x in source['ordered_modules']}
receipt_map={x['module']:x['source_sha256'] for x in receipt['modules']}
assert len(source_map)==len(source['ordered_modules']) and len(receipt_map)==len(receipt['modules'])
assert source_map==receipt_map,'Source/receipt module bindings differ'
assert receipt['whole_theta2_graph_theorem_checked']==all(x['status']=='passed' for x in receipt['modules'])
assert receipt['whole_erdos64_proved'] is False
print(json.dumps({'packet_files_verified':len(manifest['files']),'source_modules':len(source['ordered_modules']),'theta2_checked':receipt['whole_theta2_graph_theorem_checked'],'erdos64_proved':False}))
