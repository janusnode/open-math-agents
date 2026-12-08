from pathlib import Path
from collections import Counter
import hashlib,json,re
R=Path(__file__).resolve().parent;REPO=R.parents[2]
alphabet='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'
def six(code):
 word=63
 for c in code:word=64*word+alphabet.index(c)
 check=[];value=word
 while value!=63:
  check.append(alphabet[value%64]);value//=64
 assert ''.join(check[::-1])==code
 return hex(word)
metrics=[]
for i in [*range(14),15,16,17]:
 codes=json.loads((REPO/f'.oma/erdos64-round7/timeout/RAW{i}-GENERATION.json').read_text())['codes']
 counts=Counter(codes);pool=sorted(counts,key=lambda c:(-counts[c],c));index={c:j for j,c in enumerate(pool)}
 literal='['+','.join('['+','.join(map(six,pool[j:j+16]))+']' for j in range(0,len(pool),16))+']'
 ids=[index[c] for c in codes];bits=max(1,(len(pool)-1).bit_length());word=sum(v<<(bits*j) for j,v in enumerate(ids))
 assert [(word>>(bits*j))%(1<<bits) for j in range(len(ids))]==ids
 source=(R/f'PooledStage{i}.lean').read_text().replace(f'import PackedInputs{i}',f'import CompactInputs{i}').replace('import ScalarPooledCore','import PooledSixCore')
 source=re.sub(rf'(def raw{i}PooledWords : List \(List ℕ\) := )[^\n]+',lambda m:m.group(1)+literal,source)
 source=re.sub(rf'(def raw{i}PooledIds : List ℕ := )[^\n]+',lambda m:m.group(1)+f'unpackIds {len(ids)} {bits} {hex(word)}',source)
 source=source.replace('pooledFoldLeaf','sixFoldLeaf').replace('rawPatch_transition_of_scalarPooled','rawPatch_transition_of_six')
 p=R/f'SixStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'leaves':len(ids),'pool_entries':len(pool),'bits':bits,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'SIX-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
