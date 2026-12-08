"""Untrusted hybrid data transformation; Lean checks each boundary/suffix."""
from pathlib import Path
from collections import Counter
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
OLD=REPO/'.oma/erdos64-round7/initial/chunked'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def pack_assignment(m):return sum((63 if x is None else x)*64**i for i,x in enumerate(m))
def pack_code(code):
 value=127
 for ch in code:value=value*128+ord(ch)
 return value
for s in map(int,sys.argv[1:] or ['18']):
 d=json.loads((OLD/f'RAW{s}-CHUNK-TREE.json').read_text());nodes=d['nodes'];n=d['vertex_count']
 oldfacts=sorted(OLD.glob(f'Raw{s}ChunkFacts*.lean'),key=lambda p:int(re.search(r'Facts(\d+)',p.name)[1]))
 cuts=[]
 for p in oldfacts:cuts+=list(map(int,re.findall(r'theorem raw\d+_chunk_checked_(\d+)',p.read_text())))
 prefix=list(map(int,re.findall(r'theorem raw\d+_chunk_children_(\d+)',(OLD/f'Raw{s}ChunkPrefixFacts.lean').read_text())))
 assert not set(prefix)&set(cuts)
 keep=set(prefix+cuts);assert all(c in keep for i in prefix for c in nodes[i]['children'])
 codes=[x['code']for x in nodes if 'code'in x];counts=Counter(codes)
 pool=sorted(counts,key=lambda c:(-counts[c],c));index={c:i for i,c in enumerate(pool)}
 words=[pack_code(c)for c in pool];blocks=[words[i:i+16]for i in range(0,len(words),16)]
 literal='['+','.join('['+','.join(hex(w)for w in b)+']'for b in blocks)+']'
 context=(OLD/f'Raw{s}ChunkContext.lean').read_text().replace('import FullTurnHybridRefinement','import PackedHybrid')
 start=context.index(f'def raw{s}ChunkLeaf')
 context=context[:start]+f'''def raw{s}PooledWords : List (List ℕ) := {literal}
end FullTurnCertificate
'''
 (HERE/f'Raw{s}CompactContext.lean').write_text(context)
 def leafcodes(i):
  node=nodes[i]
  return [node['code']]if'code'in node else [c for k in node['children']for c in leafcodes(k)]
 def tree_name(i):return f'raw{s}ChunkNode{i}'if i in prefix else f'raw{s}CompactJob{i}.tree'
 data=f'import Raw{s}CompactContext\nnamespace FullTurnCertificate\n'
 for i in reversed(sorted(keep)):
  node=nodes[i]
  if i in prefix:
   cs='['+','.join(tree_name(c)for c in node['children'])+']'
   data+=f'def raw{s}ChunkNode{i} : AssignmentTree {n} := .node (packedAssignment {hex(pack_assignment(node["assignment"]))}) {cs}\n'
  else:
   ids=[index[c]for c in leafcodes(i)];depth=node['depth']
   data+=f'def raw{s}CompactJob{i} : PooledRefinementJob {n} := ⟨raw{s}ChunkSupport{depth},raw{s}ChunkPlan{depth},{hex(pack_assignment(node["assignment"]))},['+','.join(map(str,ids))+']⟩\n'
 data+='end FullTurnCertificate\n'
 (HERE/f'Raw{s}CompactData.lean').write_text(data)
 binding=(OLD/f'Raw{s}ChunkBindings.lean').read_text()
 binding=re.sub(r'import Raw\d+ChunkData\d+',f'import Raw{s}CompactData',binding)
 (HERE/f'Raw{s}CompactBindings.lean').write_text(binding)
 def replace_cut_names(text):
  return re.sub(rf'raw{s}ChunkNode(\d+)\b',lambda m:tree_name(int(m[1])),text)
 prefixtext=replace_cut_names((OLD/f'Raw{s}ChunkPrefixFacts.lean').read_text().replace(f'import Raw{s}ChunkBindings',f'import Raw{s}CompactBindings'))
 (HERE/f'Raw{s}CompactPrefixFacts.lean').write_text(prefixtext)
 cutgroup={}
 for p in oldfacts:
  group=int(re.search(r'Facts(\d+)',p.name)[1])
  localcuts=list(map(int,re.findall(r'theorem raw\d+_chunk_checked_(\d+)',p.read_text())))
  cutgroup.update({i:group for i in localcuts})
  text=f'''import Raw{s}CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw{s}CompactGroup{group} : List (PooledRefinementJob {n}) := ['''+','.join(f'raw{s}CompactJob{i}'for i in localcuts)+f''']
theorem raw{s}_compact_checked_{group} :
    checkPooledRefinementJobs raw{s}EdgeValues raw{s}ChunkTargets raw{s}PooledWords
      raw{s}ChunkPrune raw{s}CompactGroup{group}=true := by decide +kernel
#print axioms raw{s}_compact_checked_{group}
end FullTurnCertificate
'''
  (HERE/p.name.replace('ChunkFacts','CompactFacts')).write_text(text)
 transition=replace_cut_names((OLD/f'Raw{s}ChunkedTransition.lean').read_text().replace(f'import Raw{s}ChunkPrefixFacts',f'import Raw{s}CompactPrefixFacts'))
 transition=re.sub(rf'import Raw{s}ChunkFacts(\d+)',rf'import Raw{s}CompactFacts\1',transition)
 transition=re.sub(rf'raw{s}_chunk_evidence_(\d+)\b',lambda m:m[0]if int(m[1])in prefix else f'(pooledRefinementJob_evidence (job:=raw{s}CompactJob{m[1]}) raw{s}_compact_checked_{cutgroup[int(m[1])]} (by simp [raw{s}CompactGroup{cutgroup[int(m[1])]}]))',transition)
 (HERE/f'Raw{s}CompactTransition.lean').write_text(transition)
 generated=list(HERE.glob(f'Raw{s}Compact*.lean'))
 rec={'stage':s,'original_nodes':len(nodes),'retained_nodes':len(keep),'prefix_nodes':len(prefix),'suffix_checks':len(cuts),'leaves':len(codes),'pool_entries':len(pool),'source_bytes':sum(p.stat().st_size for p in generated),'max_suffix_leaves':max(nodes[i]['leaf_count']for i in cuts),'original_tree_sha256':sha(OLD/f'RAW{s}-CHUNK-TREE.json'),'original_source_sha256':{p.name:sha(p)for p in [*oldfacts,OLD/f'Raw{s}ChunkContext.lean',OLD/f'Raw{s}ChunkBindings.lean',OLD/f'Raw{s}ChunkPrefixFacts.lean',OLD/f'Raw{s}ChunkedTransition.lean']},'generated_source_sha256':{p.name:sha(p)for p in generated},'pool_literal_bytes':len(literal)}
 (HERE/f'RAW{s}-COMPACT-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps({k:v for k,v in rec.items()if not k.endswith('sha256')}),flush=True)
