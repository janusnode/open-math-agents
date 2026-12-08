from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
metrics=[]
for i in [*range(14),15,16,17]:
 source=(R/f'WordStage{i}.lean').read_text().replace('import WordFoldCore','import CachedWordCore')
 source=source.replace('wordFoldLeaf','cachedFoldLeaf').replace('rawPatch_transition_of_word','rawPatch_transition_of_cachedWord')
 marker=f'theorem raw{i}_packed_checked :'
 source=source.replace(marker,f'theorem raw{i}_pool_checked : checkCachedPool raw{i}PooledWords=true := by\n  decide +kernel\n'+marker)
 source=source.replace(f'raw{i}PooledIds raw{i}_packed_checked f',f'raw{i}PooledIds raw{i}_pool_checked raw{i}_packed_checked f')
 p=R/f'CachedStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'CACHED-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
