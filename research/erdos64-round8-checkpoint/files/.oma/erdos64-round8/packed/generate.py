from pathlib import Path
import ast,hashlib,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
R7=REPO/'.oma/erdos64-round7';FAST=REPO/'.oma/erdos64-round6/full-turns/checkpoint-fast-20261207-123750'
header='''import FullTurnEfficientHints
import FullTurnRawCatalog
import GenericHopOracleSound
import GenericHopRanks
import FullTurnLengthPrune
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
common=header+'''def packedHop {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option (Fin n) :=
  let w := ((rows[u.val]?).getD 0).shiftRight (6*v.val) % 64
  if h : w<n then some ⟨w,h⟩ else none
def packedNeighbors {n : ℕ} (word : ℕ) (u : Fin n) : Finset (Fin n) :=
  (List.finRange 3).foldl (fun S j =>
    let v := word.shiftRight (6*(3*u.val+j.val)) % 64
    if h : v<n then insert ⟨v,h⟩ S else S) ∅
def packedRanks {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option ℕ :=
  let d := ((rows[u.val]?).getD 0).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
'''
(HERE/'PackedHintCore.lean').write_text(common)
metrics=[]
for i in range(22):
 source=(R7/f'timeout/Raw{i}FastInputs.lean').read_text()
 hopsource=(R7/'timeout/Raw0PositiveHops.lean').read_text() if i==0 else source
 rows=ast.literal_eval(re.search(rf'def raw{i}HopRows : Array \(Array ℕ\) := (#[^\n]+)',hopsource).group(1).replace('#[','['))
 n=len(rows);assert all(len(row)==n for row in rows)
 neighbors=ast.literal_eval(re.search(rf'def raw{i}NeighborValues : Array ℕ := (#[^\n]+)',source).group(1).replace('#[','['))
 ranktext=(R7/f'timeout/Raw{i}CompactLengthInputs.lean').read_text()
 ranks=list(map(int,re.findall(r'\.leaf (\d+)',ranktext)));assert len(ranks)==n
 hops=[sum(v<<(6*j) for j,v in enumerate(row)) for row in rows]
 word=sum(v<<(6*j) for j,v in enumerate(neighbors))
 a=lambda xs:'#['+','.join(map(hex,xs))+']'
 data='import PackedHintCore\n'+header.split('namespace',1)[1]
 data='import PackedHintCore\nnamespace'+header.split('namespace',1)[1]
 data+=f'''def raw{i}PackedHopRows : Array ℕ := {a(hops)}
def raw{i}PackedNeighborWord : ℕ := {hex(word)}
def raw{i}PackedRankRows : Array ℕ := {a(ranks)}
def raw{i}FastNeighbors : Fin {n} → Finset (Fin {n}) := packedNeighbors raw{i}PackedNeighborWord
def raw{i}FastOracle : Fin {n} → Fin {n} → Option (List (Fin {n})) := hintOracle (packedHop raw{i}PackedHopRows)
def raw{i}CompactLengthOracle : Fin {n} → Fin {n} → Option ℕ := packedRanks raw{i}PackedRankRows
theorem raw{i}_fast_hop_entries : ∀u v : Fin {n},
    HopEntryAdjacent (natEdgeGraph {n} rawPatch{i}.target.edges) (packedHop raw{i}PackedHopRows) u v := by
  decide +kernel
theorem raw{i}_fast_neighbors_valid :
    neighborHintsValid (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastNeighbors := by
  change neighborHintsValid (natEdgeGraph {n} rawPatch{i}.target.edges) raw{i}FastNeighbors
  decide +kernel
theorem raw{i}_fast_oracle_valid :
    OracleValid (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastOracle :=
  hintOracle_valid_of_adjacent_hops (packedHop raw{i}PackedHopRows)
    (natEdgeGraph {n} rawPatch{i}.target.edges)
    (adjacent_hops_of_entries _ _ raw{i}_fast_hop_entries)
theorem raw{i}_compact_ranks_valid : HopRankValid (packedHop raw{i}PackedHopRows) raw{i}CompactLengthOracle := by
  decide +kernel
theorem raw{i}_compact_length_summary : LengthSummaryValid raw{i}FastOracle raw{i}CompactLengthOracle :=
  hintOracle_length_of_valid_rank (packedHop raw{i}PackedHopRows) raw{i}CompactLengthOracle raw{i}_compact_ranks_valid
#print axioms raw{i}_fast_oracle_valid
#print axioms raw{i}_fast_neighbors_valid
#print axioms raw{i}_compact_length_summary
end FullTurnCertificate
'''
 p=HERE/f'PackedInputs{i}.lean';p.write_text(data)
 metrics.append({'stage':i,'n':n,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(HERE/'GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':22,'data_and_proof_bytes':sum(m['bytes'] for m in metrics),'core_bytes':len(common.encode())}))
