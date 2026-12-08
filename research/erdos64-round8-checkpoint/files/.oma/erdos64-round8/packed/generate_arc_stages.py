from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent
metrics=[]
for i in [*range(14),15,16,17]:
 source=(R/f'SixStage{i}.lean').read_text().replace(f'import CompactInputs{i}',f'import RankInputs{i}').replace('import PooledSixCore','import ArcSixCore')
 source=source.replace(f'(lengthDegreePrune raw{i}FastNeighbors raw{i}CompactLengthOracle)',f'(arcPrune raw{i}CompactLengthOracle)')
 source=source.replace('rawPatch_transition_of_six','rawPatch_transition_of_arcSix')
 source=source.replace(f'    raw{i}FastNeighbors raw{i}FastOracle raw{i}CompactLengthOracle',f'    raw{i}FastOracle raw{i}CompactLengthOracle')
 source=source.replace(f'    raw{i}_fast_neighbors_valid raw{i}_fast_oracle_valid raw{i}_compact_length_summary',f'    raw{i}_fast_oracle_valid raw{i}_compact_length_summary')
 p=R/f'ArcStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'ARC-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
