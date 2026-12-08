from pathlib import Path
import ast,hashlib,json,re
R=Path(__file__).resolve().parent;REPO=R.parents[2]
alphabet='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'
def packword(code):return (63<<(6*len(code)))+sum(alphabet.index(c)<<(6*j) for j,c in enumerate(code))
metrics=[]
for i in [*range(14),15,16,17]:
 source=(R/f'FastStage{i}.lean').read_text().replace('import FastCachedCore','import ParityCachedCore')
 source=source.replace('foldFastCompatible','foldSetCompatible').replace('rawPatch_transition_of_fastCached','rawPatch_transition_of_parityCached')
 source=source.replace(f'(literalArcPrune raw{i}CompactLengthOracle)',f'(parityArcPrune (patchParityAnchor rawPatch{i} rawPatch{i}_positive) raw{i}CompactLengthOracle)')
 pooltext=(R/f'PoolInputs{i}.lean').read_text()
 pool=ast.literal_eval(re.search(rf'def raw{i}PooledWords : List \(List ℕ\) := ([^\n]+)',pooltext).group(1))
 flat=[w for block in pool for w in block];lookup={w:j for j,w in enumerate(flat)}
 codes=json.loads((REPO/f'.oma/erdos64-round7/timeout/RAW{i}-GENERATION.json').read_text())['codes']
 report=REPO/f'.oma/erdos64-round8/theory/optimization/PARITY-STAGE-{i:02d}.json'
 d=json.loads(report.read_text());selected=d['selected_old_leaf_indices']
 ids=[lookup[packword(codes[j])] for j in selected]
 assert len(ids)==d['new_stats']['leaves']
 bits=max(1,(len(flat)-1).bit_length());word=sum(v<<(bits*j) for j,v in enumerate(ids))
 expr=f'unpackIds {len(ids)} {bits} {hex(word)}'
 source=re.sub(rf'(def raw{i}PooledIds : List ℕ := )[^\n]+',lambda m:m.group(1)+expr,source)
 p=R/f'ParityStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'leaves':len(ids),'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'parity_metadata_sha256':hashlib.sha256(report.read_bytes()).hexdigest()})
(R/'PARITY-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics),'leaves':sum(m['leaves'] for m in metrics)}))
