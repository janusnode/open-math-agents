from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
metrics=[]
for i in range(22):
 old=(R/f'PackedInputs{i}.lean').read_text()
 neighbors=re.search(rf'def raw{i}PackedNeighborWord : ℕ := ([^\n]+)',old).group(1)
 ranks=re.search(rf'def raw{i}PackedRankRows : Array ℕ := (#[^\n]+)',old).group(1)
 n=int(re.search(rf'def raw{i}FastNeighbors : Fin (\d+)',old).group(1))
 source=f'''import DerivedRankHop
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw{i}Ranks : RankBundle := ⟨{neighbors},{ranks}⟩
theorem raw{i}_ranks_valid : RankBundleValid {n} rawPatch{i}.target.edges raw{i}Ranks := by
  decide +kernel
abbrev raw{i}FastOracle : Fin {n} → Fin {n} → Option (List (Fin {n})) := rankBundleOracle raw{i}Ranks
abbrev raw{i}CompactLengthOracle : Fin {n} → Fin {n} → Option ℕ := packedRanks raw{i}Ranks.ranks
theorem raw{i}_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch{i}.target.vertexCount rawPatch{i}.target.edges) raw{i}FastOracle := rankBundle_oracle_valid raw{i}_ranks_valid
theorem raw{i}_compact_length_summary : LengthSummaryValid raw{i}FastOracle raw{i}CompactLengthOracle :=
  rankBundle_length_summary raw{i}_ranks_valid
#print axioms raw{i}_ranks_valid
end FullTurnCertificate
'''
 p=R/f'RankInputs{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'RANK-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':22,'bytes':sum(m['bytes'] for m in metrics)}))
