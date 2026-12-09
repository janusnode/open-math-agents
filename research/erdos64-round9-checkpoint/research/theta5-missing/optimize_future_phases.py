"""Proof-only finite membership split, applied only to unstarted16..25rows."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipts=[]
for i in range(16,26):
 path=HERE/f'RowData{i:02d}.lean';before=sha(path)
 ps=[json.loads((HERE/r['file']).read_text())for r in json.loads((HERE/'RowPacketManifest.json').read_text())['packets']if r['sourceTarget']==i]
 count=len(ps[0]['phaseConstraints']);s=path.read_text();old='  unfold SharedPhaseConstraint\n  decide\nset_option maxRecDepth 100000 in\ntheorem phases_unique'
 new='  intro c hc\n  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc\n  rcases hc with '+' | '.join('rfl'for _ in range(count))+'\n  all_goals unfold SharedPhaseConstraint; decide\nset_option maxRecDepth 100000 in\ntheorem phases_unique'
 assert old in s;s=s.replace(old,new,1);path.write_text(s);receipts.append({'module':path.stem,'beforeSHA256':before,'afterSHA256':sha(path),'change':'split finite list membership before checking positive shared-label equalities; statement unchanged'})
(HERE/'PhaseProofOptimization.json').write_text(json.dumps(receipts,indent=2)+'\n')
print('optimized10unstartedproofs; no theorem statement or finite data changed')
