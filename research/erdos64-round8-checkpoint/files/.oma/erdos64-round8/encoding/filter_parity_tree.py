from pathlib import Path
import ast,copy,hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2];OLD=REPO/'.oma/erdos64-round7/initial/chunked'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for s in map(int,sys.argv[1:]or['14','18','19','20','21']):
 source=OLD/f'RAW{s}-CHUNK-TREE.json';old=json.loads(source.read_text());nodes=old['nodes'];n=old['vertex_count']
 base=json.loads((HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json').read_text());oldjobs={int(k):v for k,v in base['job_data'].items()};oldcuts=set(oldjobs);oldprefix=set(base['prefix_ids'])
 preflight_path=REPO/f'.oma/erdos64-round8/theory/optimization/PARITY-STAGE-{s}.json';preflight=json.loads(preflight_path.read_text())
 rank_source=REPO/f'.oma/erdos64-round8/packed/RankInputs{s}.lean';assert sha(rank_source)==preflight['rank_source_sha256']
 rankrows=ast.literal_eval('['+re.search(r'#\[([^\]]*)\]',rank_source.read_text())[1]+']');assert len(rankrows)==n
 anchor=old['turn'][1];assert anchor==preflight['anchor'];row=rankrows[anchor]
 def parity(m):
  for i,u in enumerate(m):
   if u is None:continue
   d=(row>>(4*u))%16
   if d<=11 and(d+i)%2!=1:return False
  return True
 for node in nodes:
  for child in node['children']:
   assert all(u is None or nodes[child]['assignment'][i]==u for i,u in enumerate(node['assignment']))
 keep=[parity(node['assignment'])for node in nodes];assert keep[0]
 filtered=copy.deepcopy(old);fnodes=filtered['nodes'];reachable=[]
 def walk(i):
  assert keep[i];reachable.append(i)
  fnodes[i]['children']=[c for c in nodes[i]['children']if keep[c]]
  for child in fnodes[i]['children']:walk(child)
 walk(0);alive=set(reachable)
 for i in reversed(reachable):
  fnodes[i]['leaf_count']=1 if'code'in fnodes[i]else sum(fnodes[c]['leaf_count']for c in fnodes[i]['children'])
  fnodes[i]['subtree_nodes']=1+sum(fnodes[c]['subtree_nodes']for c in fnodes[i]['children'])
 oldleaves=[node for node in nodes if'code'in node];assert all(node['leaf_index']==i for i,node in enumerate(oldleaves))
 selected=[node['leaf_index']for node in oldleaves if node['id']in alive]
 keys=[node['key']for node in oldleaves if node['id']in alive]
 assert selected==preflight['selected_old_leaf_indices']and keys==preflight['ordered_keys']
 assert len(alive)==preflight['new_stats']['nodes']and len(selected)==preflight['new_stats']['leaves']
 def leafindices(i,filtered_tree):
  x=fnodes[i]if filtered_tree else nodes[i]
  return[x['leaf_index']]if'code'in x else[k for c in x['children']for k in leafindices(c,filtered_tree)]
 cuts=oldcuts&alive;prefix=[i for i in base['prefix_ids']if i in alive]
 jobs={}
 selectedset=set(selected)
 for cut in cuts:
  original=oldjobs[cut];oldindices=leafindices(cut,False);assert len(oldindices)==len(original['ids'])
  ids=[wordid for k,wordid in zip(oldindices,original['ids'])if k in selectedset]
  assert leafindices(cut,True)==[k for k in oldindices if k in selectedset]
  code=original['code'];bits=base['IDbits'];idword=sum(x<<(bits*k)for k,x in enumerate(ids))
  word=code+len(ids)*1024+idword*65536;assert len(ids)<64
  jobs[cut]={'word':word,'code':code,'ids':ids}
 groups=[]
 for parent in prefix:
  pending=[];leaves=0
  def flush():
   global leaves
   if not pending:return
   groups.append({'index':len(groups),'parent':parent,'depth':fnodes[parent]['depth'],'children':list(pending),'leaves':leaves});pending.clear();leaves=0
  for child in fnodes[parent]['children']:
   if child in cuts:
    count=fnodes[child]['leaf_count']
    if pending and leaves+count>24:flush()
    pending.append(child);leaves+=count
   else:
    assert child in prefix
    flush()
  flush()
 assert sum(fnodes[i]['leaf_count']for i in cuts)==len(selected)
 assert sum(fnodes[i]['subtree_nodes']for i in cuts)+len(prefix)==len(alive)
 filtered.update({'status':'UNTRUSTED parity-filtered immutable original tree; fresh kernel facts required','old_tree_sha256':sha(source),'reachable_ids':reachable,'reachable_nodes':len(alive),'leaf_count':len(selected),'old_leaf_count':len(oldleaves),'selected_old_leaf_indices':selected,'parity_anchor':anchor})
 treeout=HERE/f'PARITY-RAW{s}-CHUNK-TREE.json';treeout.write_text(json.dumps(filtered,indent=2)+'\n')
 meta={**base,'status':'UNTRUSTED filtered jobs; OLD pool words/IDs retained, fresh kernel facts required','original_prefix_ids':base['prefix_ids'],'prefix_ids':prefix,'groups':groups,'job_data':jobs,'boundary_jobs':len(jobs),'check_groups':len(groups),'retained_prefix_nodes':len(prefix),'leaves':len(selected),'max_group_leaves':max((g['leaves']for g in groups),default=0),'filtered_tree_sha256':sha(treeout),'parity_preflight_sha256':sha(preflight_path),'empty_prefix_ids':[i for i in prefix if not fnodes[i]['children']]}
 target=HERE/f'PARITY-RAW{s}-WORD24-META.json';target.write_text(json.dumps(meta,indent=2)+'\n')
 report={'stage':s,'status':'UNTRUSTED data; all leaf indices/keys exactly match independent parity preflight','old_nodes':len(nodes),'new_nodes':len(alive),'old_leaves':len(oldleaves),'new_leaves':len(selected),'old_prefix':len(oldprefix),'new_prefix':len(prefix),'old_jobs':len(oldcuts),'new_jobs':len(jobs),'groups':len(groups),'empty_prefix_ids':meta['empty_prefix_ids'],'old_pool_IDs_preserved':True,'target_order_unchanged':True,'tree_sha256':sha(treeout),'job_meta_sha256':sha(target)}
 (HERE/f'RAW{s}-PARITY-FILTER-REPORT.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
