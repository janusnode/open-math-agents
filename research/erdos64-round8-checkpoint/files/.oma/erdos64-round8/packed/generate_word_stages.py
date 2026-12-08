from pathlib import Path
from collections import Counter
import hashlib,json,re
R=Path(__file__).resolve().parent;REPO=R.parents[2]
alphabet='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'
def word(code):
 ds=[alphabet.index(c) for c in code]
 value=(63<<(6*len(ds)))+sum(v<<(6*j) for j,v in enumerate(ds))
 assert [(value>>(6*j))%64 for j in range(len(ds))]==ds
 assert value>>(6*len(ds))==63
 return hex(value)
metrics=[]
for i in [*range(14),15,16,17]:
 codes=json.loads((REPO/f'.oma/erdos64-round7/timeout/RAW{i}-GENERATION.json').read_text())['codes']
 counts=Counter(codes);pool=sorted(counts,key=lambda c:(-counts[c],c))
 literal='['+','.join('['+','.join(map(word,pool[j:j+16]))+']' for j in range(0,len(pool),16))+']'
 source=(R/f'ArcStage{i}.lean').read_text().replace('import ArcSixCore','import WordFoldCore')
 source=re.sub(rf'(def raw{i}PooledWords : List \(List ℕ\) := )[^\n]+',lambda m:m.group(1)+literal,source)
 source=source.replace('sixFoldLeaf','wordFoldLeaf').replace('rawPatch_transition_of_arcSix','rawPatch_transition_of_word').replace('arcPrune ','literalArcPrune ')
 p=R/f'WordStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'WORD-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
