from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
generic=(HERE/'PackedWordHybrid.lean').read_text().replace('import WordFoldCore','import CachedWordCore')
generic=generic.replace('wordFoldLeaf_sound','cachedFoldLeaf_sound').replace('wordFoldLeaf','cachedFoldLeaf').replace('refinementEvidence_of_wordEnumeration','refinementEvidence_of_cachedEnumeration')
generic=generic.replace('(edges : List (ℕ×ℕ)) (targets : List NextTarget) (pool : List (List ℕ))\n    (prune', '(edges : List (ℕ×ℕ)) (targets : List NextTarget) (pool : List (List ℕ))\n    (pool_sound : checkCachedPool pool=true)\n    (prune')
generic=generic.replace('fun _ _ _ h => cachedFoldLeaf_sound h','fun _ _ _ h => cachedFoldLeaf_sound pool_sound h')
generic=generic.replace('  pool : List (List ℕ)\n  prune', '  pool : List (List ℕ)\n  pool_sound : checkCachedPool pool=true\n  prune')
generic=generic.replace('ctx.stage.edges ctx.stage.targets ctx.stage.pool\n    ctx.stage.prune', 'ctx.stage.edges ctx.stage.targets ctx.stage.pool ctx.stage.pool_sound\n    ctx.stage.prune')
assert '(pool_sound : checkCachedPool pool=true)'in generic and 'cachedFoldLeaf_sound pool_sound h'in generic
(HERE/'PackedCachedHybrid.lean').write_text(generic)
for s in map(int,sys.argv[1:]or['18']):
 source=HERE/f'Raw{s}Word24Whole.lean';text=source.read_text().replace('PackedWordHybrid','PackedCachedHybrid')
 marker=f'def raw{s}Word24Stage : HybridStage'
 position=text.index(marker)
 text=text[:position]+f'theorem raw{s}_pool_checked : checkCachedPool raw{s}PooledWords=true := by decide +kernel\n'+text[position:]
 text=text.replace(f'raw{s}PooledWords,raw{s}ChunkPrune',f'raw{s}PooledWords,raw{s}_pool_checked,raw{s}ChunkPrune')
 target=HERE/f'Raw{s}Cache24Whole.lean';target.write_text(text)
 rec={'stage':s,'status':'UNTRUSTED until strict bound receipt','source':source.name,'source_sha256':sha(source),'output':target.name,'output_sha256':sha(target),'bytes':target.stat().st_size,'generic_sha256':sha(HERE/'PackedCachedHybrid.lean'),'transformation':'same word pool and jobs; cached callback plus one closed checkCachedPool fact stored in HybridStage'}
 (HERE/f'RAW{s}-CACHE24-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
