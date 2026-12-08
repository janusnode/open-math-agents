from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
metrics=[]
for i in [*range(14),15,16,17]:
 source=(R/f'WordStage{i}.lean').read_text().replace('import WordFoldCore',f'import PoolInputs{i}\nimport LightCachedCore')
 source=re.sub(rf'(?m)^def raw{i}PooledWords : List \(List ℕ\) := [^\n]+\n','',source)
 source=source.replace(f'wordFoldLeaf raw{i}PooledWords',f'lightRankLeaf raw{i}Ranks raw{i}PooledWords')
 start=source.index(f'  rawPatch_transition_of_word avoid cover rawPatch{i}')
 end=source.index('#print axioms',start)
 source=source[:start]+f'''  rawPatch_transition_of_rankLight avoid cover rawPatch{i} rawPatch{i}_positive
    raw{i}Ranks raw{i}_ranks_valid raw{i}NextTargets raw{i}PooledWords raw{i}PooledIds
    raw{i}_pool_checked raw{i}_packed_checked f
'''+source[end:]
 p=R/f'LightStage{i}.lean';p.write_text(source)
 metrics.append({'stage':i,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
(R/'LIGHT-GENERATION.json').write_text(json.dumps({'status':'generated, not checked','stages':metrics,'total_bytes':sum(m['bytes'] for m in metrics)},indent=2)+'\n')
print(json.dumps({'stages':len(metrics),'bytes':sum(m['bytes'] for m in metrics)}))
