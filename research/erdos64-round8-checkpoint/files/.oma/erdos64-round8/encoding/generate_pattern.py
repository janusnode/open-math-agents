"""Untrusted compact boundary jobs; all assignments/streams are kernel checked."""
from pathlib import Path
from collections import Counter
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
OLD=REPO/'.oma/erdos64-round7/initial/chunked'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pack_assignment=lambda m:sum((63 if x is None else x)*64**i for i,x in enumerate(m))
def pack_code(code):
 value=127
 for ch in code:value=value*128+ord(ch)
 return value
patterns=[None]+[(t,s,f,L)for t in range(12)for s in range(12)for f in (False,True)for L in (1,2,6)]
def pattern_assignment(A,p):
 if p is None:return [None]*12
 t,s,f,L=p
 return [A[(s-((i-t)%12)if f else s+((i-t)%12))%12]if(i-t)%12<=L else None for i in range(12)]
def plus(xs,empty='[]'):
 if not xs:return empty
 if len(xs)==1:return xs[0]
 middle=len(xs)//2
 return '('+plus(xs[:middle])+'++'+plus(xs[middle:])+')'
def plusproof(xs):
 assert xs
 if len(xs)==1:return xs[0]
 middle=len(xs)//2
 return '(refinementEvidence_append '+plusproof(xs[:middle])+' '+plusproof(xs[middle:])+')'
for s in map(int,sys.argv[1:]or['18']):
 source=OLD/f'RAW{s}-CHUNK-TREE.json';d=json.loads(source.read_text());nodes=d['nodes'];n=d['vertex_count']
 oldfacts=sorted(OLD.glob(f'Raw{s}ChunkFacts*.lean'),key=lambda p:int(re.search(r'Facts(\d+)',p.name)[1]))
 cuts=[int(i)for p in oldfacts for i in re.findall(r'theorem raw\d+_chunk_checked_(\d+)',p.read_text())];cutset=set(cuts)
 prefix=[]
 def walk(i):
  if i in cutset:return
  prefix.append(i)
  for child in nodes[i]['children']:walk(child)
 walk(0)
 assert set(cuts).isdisjoint(prefix)
 assert sum(nodes[i]['subtree_nodes']for i in cuts)+len(prefix)==len(nodes)
 codes=[node['code']for node in nodes if'code'in node];counts=Counter(codes)
 pool=sorted(counts,key=lambda c:(-counts[c],c));index={c:i for i,c in enumerate(pool)}
 words=[pack_code(c)for c in pool];blocks=[words[i:i+16]for i in range(0,len(words),16)]
 literal='['+','.join('['+','.join(hex(w)for w in b)+']'for b in blocks)+']'
 def leafcodes(i):
  node=nodes[i]
  return [node['code']]if'code'in node else [c for k in node['children']for c in leafcodes(k)]
 def childcode(parent,child):
  m=nodes[parent]['assignment'];wanted=nodes[child]['assignment'];A=d['faces'][nodes[parent]['depth']]
  for k,p in enumerate(patterns):
   a=pattern_assignment(A,p);merged=[u if u is not None else v for u,v in zip(m,a)]
   if merged==wanted:return k
  raise ValueError((parent,child))
 groups=[];pieces={};pieceproofs={}
 for i in prefix:
  depth=nodes[i]['depth'];pieces[i]=[];pieceproofs[i]=[];pending=[]
  def flush():
   if not pending:return
   g=len(groups);group={'index':g,'parent':i,'depth':depth,'children':list(pending)};groups.append(group)
   pieces[i].append(f'(raw{s}PatternJobs{g}.map (patternJobTree raw{s}PatternAssignment{i} raw{s}ChunkFace{depth}))')
   pieceproofs[i].append(f'(patternJobs_evidence raw{s}_pattern_checked_{g})');pending.clear()
  for child in nodes[i]['children']:
   if child in cutset:
    pending.append(child)
    if len(pending)==4:flush()
   else:
    flush();pieces[i].append(f'[raw{s}ChunkNode{child}]')
    pieceproofs[i].append(f'(refinementEvidence_singleton raw{s}_chunk_evidence_{child})')
  flush()
 context=(OLD/f'Raw{s}ChunkContext.lean').read_text().replace('import FullTurnHybridRefinement','import PackedHybrid')
 context=context[:context.index(f'def raw{s}ChunkLeaf')]+f'def raw{s}PooledWords : List (List ℕ) := {literal}\nend FullTurnCertificate\n'
 (HERE/f'Raw{s}PackedContext.lean').write_text(context)
 data=f'import Raw{s}PackedContext\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for i in prefix:
  data+=f'def raw{s}PatternAssignment{i} : Fin 12 → Option (Fin {n}) := packedAssignment {hex(pack_assignment(nodes[i]["assignment"]))}\n'
 jobbytes=0
 for group in groups:
  g=group['index'];entries=[]
  for child in group['children']:
   code=childcode(group['parent'],child);ids=[index[c]for c in leafcodes(child)]
   entry='('+str(code)+',['+','.join(map(str,ids))+'])';entries.append(entry);jobbytes+=len(entry)
  data+=f'def raw{s}PatternJobs{g} : List (ℕ×List ℕ) := ['+','.join(entries)+']\n'
 for i in reversed(prefix):
  data+=f'def raw{s}ChunkNode{i} : AssignmentTree {n} := .node raw{s}PatternAssignment{i} {plus(pieces[i])}\n'
 data+='end FullTurnCertificate\n';(HERE/f'Raw{s}PackedData.lean').write_text(data)
 binding=f'''import Raw{s}PackedData
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw{s}_chunk_root_eq : raw{s}ChunkNode0.assignment=raw{s}ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
'''
 (HERE/f'Raw{s}PackedBindings.lean').write_text(binding)
 facts=f'import Raw{s}PackedBindings\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for group in groups:
  g=group['index'];i=group['parent'];depth=group['depth']
  facts+=f'''theorem raw{s}_pattern_checked_{g} :
    checkPatternJobs raw{s}EdgeValues raw{s}ChunkTargets raw{s}PooledWords raw{s}ChunkPrune
      raw{s}ChunkSupport{depth+1} raw{s}ChunkPlan{depth+1} raw{s}PatternAssignment{i}
      raw{s}ChunkFace{depth} raw{s}PatternJobs{g}=true := by decide +kernel
'''
 facts+='end FullTurnCertificate\n';(HERE/f'Raw{s}PackedFacts.lean').write_text(facts)
 pref=f'import Raw{s}PackedBindings\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for i in prefix:
  depth=nodes[i]['depth']
  pref+=f'''theorem raw{s}_chunk_children_{i} :
    checkRefinementChildren raw{s}ChunkPrune raw{s}ChunkSupport{depth} raw{s}ChunkNode{i}.assignment
      raw{s}ChunkRefFace{depth} (candidatePatterns raw{s}ChunkRefFace{depth}.face raw{s}ChunkNode{i}.assignment)
      raw{s}ChunkNode{i}.children=true := by decide +kernel
'''
 pref+='end FullTurnCertificate\n';(HERE/f'Raw{s}PackedPrefixFacts.lean').write_text(pref)
 trans=f'import Raw{s}PackedPrefixFacts\nimport Raw{s}PackedFacts\nnamespace FullTurnCertificate\nopen SimpleGraph\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for i in reversed(prefix):
  depth=nodes[i]['depth']
  trans+=f'''theorem raw{s}_chunk_evidence_{i} :
    RefinementEvidence raw{s}EdgeValues raw{s}ChunkTargets raw{s}ChunkPrune
      raw{s}ChunkSupport{depth} raw{s}ChunkPlan{depth} raw{s}ChunkNode{i} := by
  apply refinementEvidence_node _ _ _ _ raw{s}ChunkRefFace{depth} raw{s}ChunkPlan{depth+1}
    raw{s}ChunkNode{i} raw{s}_chunk_children_{i}
  exact {plusproof(pieceproofs[i])}
'''
 original=(OLD/f'Raw{s}ChunkedTransition.lean').read_text();tail=original[original.index(f'theorem raw{s}_chunked_transition'):]
 trans+=tail;(HERE/f'Raw{s}PackedTransition.lean').write_text(trans)
 files=[HERE/f'Raw{s}Packed{k}.lean'for k in ('Context','Data','Bindings','PrefixFacts','Facts','Transition')]
 whole='\n'.join(p.read_text()for p in files);whole=re.sub(rf'^import Raw{s}Packed[^\n]*\n','',whole,flags=re.M)
 (HERE/f'Raw{s}PackedWhole.lean').write_text(whole)
 rec={'stage':s,'original_nodes':len(nodes),'retained_prefix_nodes':len(prefix),'boundary_jobs':len(cuts),'check_groups':len(groups),'leaves':len(codes),'pool_entries':len(pool),'pool_literal_bytes':len(literal),'job_entry_literal_bytes':jobbytes,'source_bytes':sum(p.stat().st_size for p in files),'whole_bytes':len(whole.encode()),'tree_source_sha256':sha(source),'source_sha256':{p.name:sha(p)for p in files},'whole_sha256':sha(HERE/f'Raw{s}PackedWhole.lean'),'groups':groups,'prefix_ids':prefix}
 (HERE/f'RAW{s}-PATTERN-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps({k:v for k,v in rec.items()if k not in ('groups','prefix_ids','source_sha256')}),flush=True)
