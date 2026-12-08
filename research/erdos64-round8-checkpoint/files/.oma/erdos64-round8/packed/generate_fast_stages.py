from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
metrics=[]
for i in [*range(14),15,16,17]:
 source=(R/f'CachedStage{i}.lean').read_text().replace('import CachedWordCore',f'import PoolInputs{i}\nimport FastCachedCore')
 source=re.sub(rf'(?m)^def raw{i}PooledWords : List \(List ℕ\) := [^\n]+\n','',source)
 source=re.sub(rf'(?m)^theorem raw{i}_pool_checked :[^\n]+\n  decide \+kernel\n','',source)
 source=source.replace('foldEnumeration','foldFastCompatible').replace('rawPatch_transition_of_cachedWord','rawPatch_transition_of_fastCached')
 p=R/f'FastStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'FAST-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
