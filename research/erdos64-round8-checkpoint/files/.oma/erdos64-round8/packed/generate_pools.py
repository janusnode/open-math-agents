from pathlib import Path
from collections import Counter
import ast,hashlib,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2];R7=REPO/'.oma/erdos64-round7'
stages=[*range(14),15,16,17]
def word(code):
 v=127
 for c in code:v=128*v+ord(c)
 return hex(v)
metrics=[]
for i in stages:
 d=json.loads((R7/f'timeout/RAW{i}-GENERATION.json').read_text());codes=d['codes']
 original=(R7/f'timeout/Raw{i}Transition.lean').read_text() if i else (R7/'timeout/Raw0FastInputs.lean').read_text()
 stream=''.join(ast.literal_eval(re.search(rf'def raw{i}CertificateChars : List Char := (\[[^\n]+\])',original).group(1)))
 assert ''.join(codes)==stream
 targets=re.search(rf'def raw{i}NextTargets : List NextTarget := ([^\n]+)',original).group(1)
 counts=Counter(codes);pool=sorted(counts,key=lambda c:(-counts[c],c));index={c:j for j,c in enumerate(pool)}
 blocks=[pool[j:j+16] for j in range(0,len(pool),16)]
 literal='['+','.join('['+','.join(map(word,b))+']' for b in blocks)+']'
 ids='['+','.join(str(index[c]) for c in codes)+']'
 source=f'''import PackedInputs{i}
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw{i}NextTargets : List NextTarget := {targets}
def raw{i}PooledWords : List (List ℕ) := {literal}
def raw{i}PooledIds : List ℕ := {ids}
theorem raw{i}_packed_checked :
    foldEnumeration (pooledFoldLeaf raw{i}PooledWords raw{i}NextTargets rawPatch{i}.target.edges)
      (lengthDegreePrune raw{i}FastNeighbors raw{i}CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch{i} rawPatch{i}_positive))
      (patchRootAssignment rawPatch{i} rawPatch{i}_positive)
      (patchFaceFunctions rawPatch{i} rawPatch{i}_positive) raw{i}PooledIds=some [] := by
  decide +kernel
theorem raw{i}_transition {{V : Type*}} [Fintype V] {{G : SimpleGraph V}} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw{i}NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch{i} rawPatch{i}_positive
    raw{i}FastNeighbors raw{i}FastOracle raw{i}CompactLengthOracle
    raw{i}_fast_neighbors_valid raw{i}_fast_oracle_valid raw{i}_compact_length_summary
    raw{i}NextTargets raw{i}PooledWords raw{i}PooledIds raw{i}_packed_checked f
#print axioms raw{i}_transition
end FullTurnCertificate
'''
 p=HERE/f'PooledStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'leaves':len(codes),'pool_entries':len(pool),'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(HERE/'POOL-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(stages),'bytes':sum(m['bytes'] for m in metrics)}))
