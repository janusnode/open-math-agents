from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2];OLD=REPO/'.oma/erdos64-round7/initial/chunked'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def plus(xs):
 if not xs:return'[]'
 if len(xs)==1:return xs[0]
 mid=len(xs)//2;return'('+plus(xs[:mid])+'++'+plus(xs[mid:])+')'
def proofplus(xs):
 assert xs
 if len(xs)==1:return xs[0]
 mid=len(xs)//2;return'(refinementEvidence_append '+proofplus(xs[:mid])+' '+proofplus(xs[mid:])+')'
core=(HERE/'PackedHybridFastCore.lean').read_text()
marker='def PatternContext.node '
position=core.index(marker)
extra='''def PatternContext.runTrees {n k : ℕ} (ctx : PatternContext n)
    (jobs : Fin k → List ℕ) : List (AssignmentTree n) :=
  (List.finRange k).flatMap (fun i => (jobs i).map ctx.tree)

theorem PatternContext.runEvidence {n k : ℕ} (ctx : PatternContext n)
    {jobs : Fin k → List ℕ} (checked : ∀i,ctx.check (jobs i)=true) :
    ∀tree∈ctx.runTrees jobs, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree := by
  intro tree ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact PatternContext.evidence (checked i) tree hi

'''
core=core[:position]+extra+core[position:]
core=core.replace('#print axioms PatternContext.step','#print axioms PatternContext.step\n#print axioms PatternContext.runEvidence')
(HERE/'PackedHybridRunCore.lean').write_text(core)
reports=[]
for s in map(int,sys.argv[1:]or['18']):
 source=HERE/f'Raw{s}CachedFast24Whole.lean';text=source.read_text()
 tree=json.loads((OLD/f'RAW{s}-CHUNK-TREE.json').read_text());nodes=tree['nodes']
 data=json.loads((HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json').read_text());prefix=data['prefix_ids'];jobs={int(k):v for k,v in data['job_data'].items()};cuts=set(jobs)
 groupbychild={c:g for g in data['groups']for c in g['children']}
 stages=re.search(rf'^def raw{s}Word24Stage : HybridStage (\d+) := .+$',text,re.M);n=int(stages[1])
 prelude=text[:stages.start()].replace('PackedHybridFastCore','PackedHybridRunCore')
 stage=stages[0]+'\n'
 contexts='\n'.join(re.findall(rf'^def raw{s}Word24Context\d+ :[^\n]+',text,re.M))+'\n'
 runs=[];pieces={};proofs={}
 for parent in prefix:
  pieces[parent]=[];proofs[parent]=[];pending=[]
  def flush():
   if not pending:return
   groups=[];cursor=0
   while cursor<len(pending):
    g=groupbychild[pending[cursor]];children=g['children']
    assert g['parent']==parent and pending[cursor:cursor+len(children)]==children
    groups.append(g);cursor+=len(children)
   rid=len(runs);runs.append({'index':rid,'parent':parent,'groups':groups,'children':list(pending)})
   pieces[parent].append(f'(raw{s}Word24Context{parent}.runTrees raw{s}RunJobs{rid})')
   proofs[parent].append(f'(raw{s}Word24Context{parent}.runEvidence raw{s}_run_checked_{rid})')
   pending.clear()
  for child in nodes[parent]['children']:
   if child in cuts:pending.append(child)
   else:
    flush();pieces[parent].append(f'[raw{s}ChunkNode{child}]');proofs[parent].append(f'(refinementEvidence_singleton raw{s}_chunk_evidence_{child})')
  flush()
 body='open SimpleGraph\n'+stage+contexts
 for run in runs:
  rid=run['index'];entries=[]
  for g in run['groups']:
   entries.append('['+','.join(hex(jobs[c]['word'])for c in g['children'])+']')
  body+=f'def raw{s}RunJobs{rid} : Fin {len(entries)} → List ℕ := !['+','.join(entries)+']\n'
 for parent in reversed(prefix):
  body+=f'def raw{s}ChunkNode{parent} : AssignmentTree {n} := raw{s}Word24Context{parent}.node {plus(pieces[parent])}\n'
 root=re.search(rf'^theorem raw{s}_chunk_root_eq\b[\s\S]*?(?=^end FullTurnCertificate)',text,re.M)[0]
 body+=root+'\n'
 for parent in prefix:
  body+=f'theorem raw{s}_chunk_children_{parent} : raw{s}Word24Context{parent}.c raw{s}ChunkNode{parent}.children=true := by decide +kernel\n'
 for run in runs:
  rid=run['index'];k=len(run['groups']);parent=run['parent']
  step='fin_cases i\n  decide +kernel'if k==1 else'fin_cases i <;> decide +kernel'
  body+=f'''theorem raw{s}_run_checked_{rid} : ∀i : Fin {k},raw{s}Word24Context{parent}.check (raw{s}RunJobs{rid} i)=true := by
  intro i
  {step}
'''
 for parent in reversed(prefix):
  body+=f'''theorem raw{s}_chunk_evidence_{parent} : raw{s}Word24Context{parent}.E raw{s}ChunkNode{parent} :=
  PatternContext.step (ctx:=raw{s}Word24Context{parent}) raw{s}_chunk_children_{parent} {proofplus(proofs[parent])}
'''
 tail=text[text.index(f'theorem raw{s}_chunked_transition'):]
 out=prelude+body+tail;target=HERE/f'Raw{s}CachedRun24Whole.lean';target.write_text(out)
 oldwords=[jobs[c]['word']for g in data['groups']for c in g['children']]
 newwords=[jobs[c]['word']for run in runs for g in run['groups']for c in g['children']]
 assert oldwords==newwords and sum(len(run['groups'])for run in runs)==data['check_groups']
 record={'stage':s,'status':'UNTRUSTED until fresh strict bound receipt','source':source.name,'source_sha256':sha(source),'output':target.name,'output_sha256':sha(target),'bytes':target.stat().st_size,'prior_bytes':source.stat().st_size,'generic_sha256':sha(HERE/'PackedHybridRunCore.lean'),'runs':len(runs),'prior_groups':data['check_groups'],'max_cases_per_run':max(len(run['groups'])for run in runs),'max_leaf_chunk_unchanged':data['max_group_leaves'],'all_job_words_and_order_exactly_preserved':True,'run_data':[{'index':r['index'],'parent':r['parent'],'prior_group_ids':[g['index']for g in r['groups']]}for r in runs]}
 (HERE/f'RAW{s}-CACHED-RUN24-GENERATION.json').write_text(json.dumps(record,indent=2)+'\n');reports.append(record)
 print(json.dumps({k:v for k,v in record.items()if k!='run_data'}),flush=True)
def projection(path):
 t=path.read_text();t=re.sub(r'^import[^\n]*\n','',t,flags=re.M);t=re.sub(r'#print[^\n]*\n','',t)
 t=re.sub(r'\b(?:raw\d+[A-Za-z0-9_]*|raw\d+_[A-Za-z0-9_]+|packedAssignment|RefinementEvidence|refinementEvidence_node|AssignmentTree|PartialState|Finset|RefinementFace|NextTarget|PatternContext|HybridStage|refinementEvidence_append|refinementEvidence_singleton)\b','aa',t);t=re.sub(r'\s+',' ',t);return len(t.encode())
summary={'status':'Source projection only; run theorem chunks retain original exact job groups','stages':[{'stage':r['stage'],'prior_twochar':projection(HERE/r['source']),'run_twochar':projection(HERE/r['output']),'raw_saved':r['prior_bytes']-r['bytes'],'runs':r['runs'],'groups':r['prior_groups'],'max_cases':r['max_cases_per_run']}for r in reports]}
summary['twochar_bytes_saved']=sum(r['prior_twochar']-r['run_twochar']for r in summary['stages']);summary['raw_bytes_saved']=sum(r['raw_saved']for r in summary['stages'])
(HERE/'CACHED-RUN24-BYTES.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
