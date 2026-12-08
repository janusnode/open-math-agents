from pathlib import Path
import hashlib,json
r=Path(__file__).resolve().parent
m=json.loads((r/'PACKET-MANIFEST.json').read_text())
for n,h in m['files'].items():
 p=r/n;assert p.is_file() and not p.is_symlink();assert hashlib.sha256(p.read_bytes()).hexdigest()==h,n
print('All packet file hashes verified.')
