from pathlib import Path
import ast,hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
generic=(HERE/'PackedHybridCore.lean').read_text().replace('import FullTurnHybridRefinement','import FullTurnHybridRefinement\nimport FastCompatible')
generic=generic.replace('  foldEnumeration leaf prune S m faces input\n','  foldFastCompatible leaf prune S m faces input\n',1)
generic=generic.replace('runHybridFold leaf prune S m faces input=foldEnumeration leaf prune S m faces input := rfl','runHybridFold leaf prune S m faces input=foldEnumeration leaf prune S m faces input :=\n  foldFastCompatible_eq leaf prune S m faces input')
(HERE/'PackedHybridFastCore.lean').write_text(generic)
mode=sys.argv[1]if len(sys.argv)>1 else'Cached'
assert mode in('Cached','Light')
for s in map(int,sys.argv[2:]or['18']):
 source=HERE/f'Raw{s}Word24Whole.lean';text=source.read_text()
 imported=REPO/f'.oma/erdos64-round8/packed/PoolInputs{s}.lean'
 pattern=rf'^def raw{s}PooledWords : List \(List ℕ\) := (.+)$'
 own=ast.literal_eval(re.search(pattern,text,re.M)[1]);other=ast.literal_eval(re.search(pattern,imported.read_text(),re.M)[1])
 assert own==other,'root pool words or ordering changed'
 text=re.sub(pattern+'\n','',text,flags=re.M)
 core='CachedWordCore'if mode=='Cached'else'LightCachedCore'
 text=text.replace('import PackedWordHybrid',f'import PackedHybridFastCore\nimport {core}\nimport PoolInputs{s}')
 stage=re.search(rf'^def raw{s}Word24Stage : HybridStage (\d+) := .+$',text,re.M)
 n=int(stage[1]);bits=json.loads((HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json').read_text())['IDbits']
 if mode=='Cached':
  leaf=f'cachedFoldLeaf (n:={n}) raw{s}PooledWords raw{s}ChunkTargets raw{s}EdgeValues'
  sound=f'(fun _ _ _ h => cachedFoldLeaf_sound raw{s}_pool_checked h)'
 else:
  leaf=f'lightRankLeaf (n:={n}) raw{s}Ranks raw{s}PooledWords raw{s}ChunkTargets raw{s}EdgeValues'
  sound=f'(fun _ _ _ h => lightRankLeaf_sound raw{s}_ranks_valid raw{s}_pool_checked h)'
 replacement=f'def raw{s}Word24Stage : HybridStage {n} := ⟨raw{s}EdgeValues,raw{s}ChunkTargets,{leaf},{sound},raw{s}ChunkPrune,{bits}⟩'
 text=text[:stage.start()]+replacement+text[stage.end():]
 target=HERE/f'Raw{s}{mode}Fast24Whole.lean';target.write_text(text)
 record={'status':'UNTRUSTED until fresh strict bound receipt','stage':s,'mode':mode,'source':target.name,'bytes':target.stat().st_size,'sha256':sha(target),'generic_sha256':sha(HERE/'PackedHybridFastCore.lean'),'pool_import':str(imported),'pool_source_sha256':sha(imported),'pool_exactly_matches_prior_word_stage':True,'all_job_data_unchanged':True,'suffix_fold':'foldFastCompatible, proved equal to original foldEnumeration'}
 (HERE/f'RAW{s}-{mode.upper()}-FAST24-GENERATION.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record),flush=True)
