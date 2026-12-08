from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent;REPO=R.parents[2]
metrics=[]
for i in range(22):
 p=R/f'CachedStage{i}.lean'
 if not p.exists():p=R.parent/'encoding'/f'Raw{i}Word24Whole.lean'
 source=p.read_text()
 line=re.search(rf'(?m)^def raw{i}PooledWords : List \(List ℕ\) := [^\n]+',source).group()
 data=f'''import CachedWordCore
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
{line}
theorem raw{i}_pool_checked : checkCachedPool raw{i}PooledWords=true := by
  decide +kernel
#print axioms raw{i}_pool_checked
end FullTurnCertificate
'''
 out=R/f'PoolInputs{i}.lean';out.write_text(data)
 metrics.append({'stage':i,'input':str(p),'input_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':out.stat().st_size,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()})
(R/'POOL-INPUT-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':22,'bytes':sum(m['bytes'] for m in metrics)}))
