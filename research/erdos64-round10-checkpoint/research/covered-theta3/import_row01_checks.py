from pathlib import Path
import hashlib,json,re,shutil
H=Path(__file__).resolve().parent
F=H.parent/'local-audit/c3-prefix-fallback/row01-suffix'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ALLOWED={'propext','Classical.choice','Quot.sound'}
rows=[]
for i in range(14):
 n=f'C3Part01G{i:02d}'
 receipt=F/'build'/f'{n}.receipt.json'
 if not receipt.exists():continue
 r=json.loads(receipt.read_text())
 if r['status']!='passed':continue
 assert sha(H/f'{n}.lean')==sha(F/f'{n}.lean')==r['source_sha256'],n
 assert sha(F/'build'/f'{n}.olean')==r['output_sha256'],n
 assert sha(F/'build'/f'{n}.log')==r['log_sha256'],n
 text=(F/'build'/f'{n}.log').read_text()
 assert 'sorryAx' not in text and 'error:' not in text,n
 for line in text.splitlines():
  if 'depends on axioms:' in line:
   assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=ALLOWED,(n,line)
 for ext in ['olean','log','receipt.json']:
  src=F/'build'/f'{n}.{ext}';dest=H/'build'/f'{n}.{ext}'
  if not dest.exists() or sha(src)!=sha(dest):shutil.copyfile(src,dest)
 rows.append(dict(module=n,source_sha256=r['source_sha256'],object_sha256=r['output_sha256'],foreignReceipt=str(receipt)))
(H/'ROW01-IMPORTED-CHECKS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(imported=len(rows),total=14,modules=[x['module'] for x in rows])))
