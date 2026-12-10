from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
H=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ALLOWED={'propext','Classical.choice','Quot.sound'}
verified={};issues=[];failures=[]
for p in sorted((H/'build').glob('*.receipt.json')):
 r=json.loads(p.read_text());n=r['module'];source=H/f'{n}.lean'
 if r['status']!='passed':
  failures.append(dict(module=n,status=r['status'],receipt=str(p),source_sha256=r['source_sha256']));continue
 if not source.exists():continue
 if sha(source)!=r['source_sha256']:issues.append(dict(module=n,issue='source_changed_after_receipt'));continue
 obj=H/'build'/f'{n}.olean';log=H/'build'/f'{n}.log'
 assert obj.exists() and sha(obj)==r['output_sha256'],n
 assert log.exists() and sha(log)==r['log_sha256'],n
 text=log.read_text();assert 'sorryAx' not in text and 'error:' not in text,n
 for line in text.splitlines():
  if 'depends on axioms:' in line:assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=ALLOWED,(n,line)
 verified[n]=dict(source=str(source),source_sha256=sha(source),source_bytes=source.stat().st_size,object_sha256=sha(obj),log_sha256=sha(log),receipt_sha256=sha(p),seconds=r['seconds'],peak_rss_bytes=r['peak_rss_bytes'])
rows=[]
for i,n in enumerate([30,38,35,36,35,43,42,40,42,41]):
 queue=H/f'C3Case{i:02d}-suffix-queue.json'
 suffix=json.loads(queue.read_text()) if queue.exists() else ([p.stem for p in sorted(H.glob('C3Terminal05G*.lean'))] if i==5 else ['C3Check00'])
 rows.append(dict(row=i,vertexCount=n,suffixModules=len(suffix),suffixChecked=sum(x in verified for x in suffix),evidenceChecked=(f'C3Evidence{i:02d}' if i else 'C3Row00') in verified,terminalClosed=f'C3Terminal{i:02d}Audit' in verified))
closed='C3DAGClosure' in verified and 'C3DAGClosureAudit' in verified
out=dict(timestampUTC=datetime.now(timezone.utc).isoformat(),scope='ONLY k4NextGraph false true, the retained30-vertex conditional model',completeNative30Case=closed,fullErdos64Solved=False,site512KiBPackageClaim=False,verifiedOwnerModules=verified,rows=rows,stalePassedReceipts=issues,currentFailureReceipts=failures,exactFinalAudit=str(H/'build/C3DAGClosureAudit.log') if closed else None)
(H/'NATIVE-CHECKPOINT.json').write_text(json.dumps(out,indent=2)+'\n');(H/'C3-CURRENT-CASE-STATUS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(completeNative30Case=closed,verifiedOwnerModuleCount=len(verified),rows=rows,stalePassedReceipts=issues),indent=2))
