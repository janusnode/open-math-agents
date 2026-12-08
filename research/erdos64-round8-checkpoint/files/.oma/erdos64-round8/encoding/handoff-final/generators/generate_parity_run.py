from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
source=(HERE/'generate_run_pattern.py').read_text()
source=source.replace("(OLD/f'RAW{s}-CHUNK-TREE.json')","(HERE/f'PARITY-RAW{s}-CHUNK-TREE.json')")
source=source.replace("(HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json')","(HERE/f'PARITY-RAW{s}-WORD24-META.json')")
source=source.replace('PackedHybridRunCore','PackedHybridParityRunCore').replace('Raw{s}CachedRun24Whole','Raw{s}ParityCachedRun24Whole')
source=source.replace('RAW{s}-CACHED-RUN24-GENERATION','RAW{s}-PARITY-CACHED-RUN24-GENERATION').replace('CACHED-RUN24-BYTES','PARITY-CACHED-RUN24-BYTES')
source=source.replace(' assert xs\n'," if not xs:return 'refinementEvidence_nil'\n assert xs\n")
nil='''theorem refinementEvidence_nil {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} :
    ∀tree∈([] : List (AssignmentTree n)), RefinementEvidence edges targets prune S faces tree := by
  intro tree h
  simp at h

'''
source=source.replace('core=core[:position]+extra+core[position:]','core=core[:position]+extra+'+repr(nil)+'+core[position:]')
exec(compile(source,str(__file__),'exec'),globals())
for s in map(int,sys.argv[1:]or['18']):
 target=HERE/f'Raw{s}ParityCachedRun24Whole.lean';text=target.read_text();meta=json.loads((HERE/f'PARITY-RAW{s}-WORD24-META.json').read_text());prefix=set(meta['prefix_ids'])
 text=text.replace('import ArcPruneLiteral','import ParityPrune')
 text=text.replace(f'literalArcPrune raw{s}CompactLengthOracle',f'parityArcPrune (patchParityAnchor rawPatch{s} rawPatch{s}_positive) raw{s}CompactLengthOracle')
 text=text.replace('rawPatch_transition_of_literalArcEvidence','rawPatch_transition_of_parityArcEvidence')
 text=re.sub(rf'^def raw{s}Word24Context(\d+) :[^\n]*\n',lambda m:m[0]if int(m[1])in prefix else'',text,flags=re.M)
 target.write_text(text)
 recordpath=HERE/f'RAW{s}-PARITY-CACHED-RUN24-GENERATION.json';record=json.loads(recordpath.read_text())
 record['pre_parity_whole_sha256']=record['output_sha256'];record['output_sha256']=sha(target);record['bytes']=target.stat().st_size
 record['status']='UNTRUSTED until fresh strict kernel check; necessary parity prune, exact old pool IDs retained'
 record['all_filtered_job_words_and_order_exactly_preserved']=record.pop('all_job_words_and_order_exactly_preserved')
 record['filtered_metadata_sha256']=sha(HERE/f'PARITY-RAW{s}-WORD24-META.json')
 record['old_leaf_count']=json.loads((HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json').read_text())['leaves']
 record['new_leaf_count']=meta['leaves'];record['pool_ids_preserved']=True;record['target_order_unchanged']=True
 recordpath.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:v for k,v in record.items()if k!='run_data'}),flush=True)
