"""Untrusted six-bit witness/pattern jobs; every occurrence is kernel checked."""
from pathlib import Path
import os
HERE=Path(__file__).resolve().parent
exec((HERE/'generate_pattern.py').read_text().split('for s in map')[0])
alphabet='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-'
def pack_code(code):
 word=63
 for ch in code:word=word*64+alphabet.index(ch)
 return word
def unpack_code(word):
 out=[]
 for _ in range(64):
  if word==63:return ''.join(reversed(out))
  assert word>=64
  out.append(alphabet[word%64]);word//=64
 raise AssertionError('fuel')
leaflimit=int(os.environ.get('OMA_PATTERN_LEAF_LIMIT','96'))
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
 assert sum(nodes[i]['subtree_nodes']for i in cuts)+len(prefix)==len(nodes)
 codes=[node['code']for node in nodes if'code'in node];counts=Counter(codes)
 pool=sorted(counts,key=lambda c:(-counts[c],c));index={c:i for i,c in enumerate(pool)}
 bits=max(1,(len(pool)-1).bit_length());words=[pack_code(c)for c in pool]
 assert [unpack_code(word)for word in words]==pool
 blocks=[words[i:i+16]for i in range(0,len(words),16)]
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
  depth=nodes[i]['depth'];pieces[i]=[];pieceproofs[i]=[];pending=[];pending_leaves=0
  def flush():
   global pending_leaves
   if not pending:return
   g=len(groups);groups.append({'index':g,'parent':i,'depth':depth,'children':list(pending),'leaves':pending_leaves})
   pieces[i].append(f'(raw{s}SixJobs{g}.map raw{s}SixContext{i}.tree)')
   pieceproofs[i].append(f'(PatternContext.evidence raw{s}_six_checked_{g})')
   pending.clear();pending_leaves=0
  for child in nodes[i]['children']:
   if child in cutset:
    if pending and pending_leaves+nodes[child]['leaf_count']>leaflimit:flush()
    pending.append(child);pending_leaves+=nodes[child]['leaf_count']
   else:
    flush();pieces[i].append(f'[raw{s}ChunkNode{child}]')
    pieceproofs[i].append(f'(refinementEvidence_singleton raw{s}_chunk_evidence_{child})')
  flush()
 context=(OLD/f'Raw{s}ChunkContext.lean').read_text().replace('import FullTurnHybridRefinement','import PackedSixHybrid')
 context=context[:context.index(f'def raw{s}ChunkLeaf')]+f'def raw{s}PooledWords : List (List ℕ) := {literal}\nend FullTurnCertificate\n'
 (HERE/f'Raw{s}SixContext.lean').write_text(context)
 data=f'import Raw{s}SixContext\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 data+=f'def raw{s}SixStage : HybridStage {n} := ⟨raw{s}EdgeValues,raw{s}ChunkTargets,raw{s}PooledWords,raw{s}ChunkPrune,{bits}⟩\n'
 for i in prefix:
  depth=nodes[i]['depth']
  data+=f'def raw{s}SixContext{i} : PatternContext {n} := ⟨raw{s}SixStage,raw{s}ChunkSupport{depth},raw{s}ChunkRefFace{depth},raw{s}ChunkPlan{depth+1},packedAssignment {hex(pack_assignment(nodes[i]["assignment"]))}⟩\n'
 jobbytes=0;alljobs={}
 for group in groups:
  g=group['index'];entries=[]
  for child in group['children']:
   code=childcode(group['parent'],child);ids=[index[c]for c in leafcodes(child)]
   assert len(ids)<64 and code<1024
   idword=sum(x<<(bits*k)for k,x in enumerate(ids))
   word=code+len(ids)*1024+idword*65536
   decodedids=[(word//65536>>(bits*k))%(2**bits)for k in range(word//1024%64)]
   assert word%1024==code and decodedids==ids
   entries.append(hex(word));jobbytes+=len(hex(word));alljobs[child]={'word':word,'code':code,'ids':ids}
  data+=f'def raw{s}SixJobs{g} : List ℕ := ['+','.join(entries)+']\n'
 for i in reversed(prefix):
  data+=f'def raw{s}ChunkNode{i} : AssignmentTree {n} := raw{s}SixContext{i}.node {plus(pieces[i])}\n'
 data+='end FullTurnCertificate\n';(HERE/f'Raw{s}SixData.lean').write_text(data)
 binding=f'''import Raw{s}SixData
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw{s}_chunk_root_eq : raw{s}ChunkNode0.assignment=raw{s}ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
'''
 (HERE/f'Raw{s}SixBindings.lean').write_text(binding)
 facts=f'import Raw{s}SixBindings\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for group in groups:
  g=group['index'];i=group['parent']
  facts+=f'theorem raw{s}_six_checked_{g} : raw{s}SixContext{i}.check raw{s}SixJobs{g}=true := by decide +kernel\n'
 facts+='end FullTurnCertificate\n';(HERE/f'Raw{s}SixFacts.lean').write_text(facts)
 pref=f'import Raw{s}SixBindings\nnamespace FullTurnCertificate\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for i in prefix:
  depth=nodes[i]['depth']
  pref+=f'theorem raw{s}_chunk_children_{i} : raw{s}SixContext{i}.c raw{s}ChunkNode{i}.children=true := by decide +kernel\n'
 pref+='end FullTurnCertificate\n';(HERE/f'Raw{s}SixPrefixFacts.lean').write_text(pref)
 trans=f'import Raw{s}SixPrefixFacts\nimport Raw{s}SixFacts\nnamespace FullTurnCertificate\nopen SimpleGraph\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
 for i in reversed(prefix):
  depth=nodes[i]['depth']
  trans+=f'''theorem raw{s}_chunk_evidence_{i} : raw{s}SixContext{i}.E raw{s}ChunkNode{i} :=
  PatternContext.step (ctx:=raw{s}SixContext{i}) raw{s}_chunk_children_{i} {plusproof(pieceproofs[i])}
'''
 original=(OLD/f'Raw{s}ChunkedTransition.lean').read_text();tail=original[original.index(f'theorem raw{s}_chunked_transition'):]
 tail=tail.replace(f'have hcert := raw{s}_chunk_evidence_0',f'have hcert : RefinementEvidence raw{s}EdgeValues raw{s}ChunkTargets raw{s}ChunkPrune raw{s}ChunkSupport0 raw{s}ChunkPlan0 raw{s}ChunkNode0 := raw{s}_chunk_evidence_0')
 trans+=tail
 (HERE/f'Raw{s}SixTransition.lean').write_text(trans)
 files=[HERE/f'Raw{s}Six{k}.lean'for k in ('Context','Data','Bindings','PrefixFacts','Facts','Transition')]
 whole='\n'.join(p.read_text()for p in files);whole=re.sub(rf'^import Raw{s}Six[^\n]*\n','',whole,flags=re.M)
 (HERE/f'Raw{s}SixWhole.lean').write_text(whole)
 rec={'stage':s,'original_nodes':len(nodes),'retained_prefix_nodes':len(prefix),'boundary_jobs':len(cuts),'check_groups':len(groups),'leaves':len(codes),'pool_entries':len(pool),'IDbits':bits,'group_leaf_limit':leaflimit,'max_group_leaves':max(g['leaves']for g in groups),'pool_literal_bytes':len(literal),'job_entry_literal_bytes':jobbytes,'source_bytes':sum(p.stat().st_size for p in files),'whole_bytes':len(whole.encode()),'tree_source_sha256':sha(source),'source_sha256':{p.name:sha(p)for p in files},'whole_sha256':sha(HERE/f'Raw{s}SixWhole.lean'),'groups':groups,'prefix_ids':prefix,'job_data':alljobs}
 (HERE/f'RAW{s}-SIX-PATTERN-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps({k:v for k,v in rec.items()if k not in ('groups','prefix_ids','source_sha256','job_data')}),flush=True)
