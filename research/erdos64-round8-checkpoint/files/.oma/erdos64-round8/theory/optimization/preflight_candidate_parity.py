from pathlib import Path
import json,sys,time,hashlib,re,collections
HERE=Path(__file__).resolve().parent;REPO=Path('$REPO');R7=REPO/'.oma/erdos64-round7';R8=REPO/'.oma/erdos64-round8'
BASEFILE=R7/'initial/fast-lookup/generate_literal_state_tree.py';BASE=BASEFILE.read_text().split('nodes=[];leaves=[];')[0]
PRE=json.loads((R7/'initial/degree/scalar-only/PREFLIGHT-ALL22.json').read_text());reports=[]
for stage in range(22):
 sys.argv=[str(BASEFILE),str(stage)];ns={'__file__':str(BASEFILE),'__name__':'parity_preflight_defs'};exec(compile(BASE,'literal_tree_defs','exec'),ns)
 p=ns['p'];n=ns['n'];faces=ns['faces'];alphabet=ns['alphabet'];paths=ns['paths'];anchor=p['turn'][1]
 rankfile=R8/'packed'/f'RankInputs{stage}.lean';text=rankfile.read_text();mat=re.search(r'#\[([^\]]*)\]',text);assert mat
 rankwords=[int(x.strip(),0) for x in mat.group(1).split(',') if x.strip()];assert len(rankwords)==n
 lengths={(u,v):(lambda x:x if x<=11 else None)((rankwords[u]>>(4*v))&15) for u in range(n) for v in range(n)}
 assert all(lengths[u,v]==(None if paths[u,v] is None else len(paths[u,v])-1) for u in range(n) for v in range(n)),stage
 anchorrow=[lengths[anchor,u] for u in range(n)];assert all(x is not None for x in anchorrow),stage
 adj=[set() for _ in range(n)]
 for u,v in p['edges']:adj[u].add(v);adj[v].add(u)
 bfs={anchor:0};q=collections.deque([anchor])
 while q:
  u=q.popleft()
  for v in adj[u]:
   if v not in bfs:bfs[v]=bfs[u]+1;q.append(v)
 assert len(bfs)==n and max(bfs.values())<=11
 stats={'nodes':0,'leaves':0,'candidate_slots':0,'compatible':0,'parity_rejects':0,'length_rejects':0,'candidate_parity_rejects':0,'compatibility_checks':0};keys=[]
 def scalar(m):
  for i,u in enumerate(m):
   if u is None:continue
   for j,v in enumerate(m):
    if v is None:continue
    d=(j-i)%12
    if d>6:continue
    length=lengths[u,v]
    if length is not None and length+d<12 and length!=d:return False
  return True
 def parity(m):return all(u is None or lengths[anchor,u] is None or (lengths[anchor,u]+i)%2==1 for i,u in enumerate(m))
 def rec(depth,S,m):
  stats['nodes']+=1
  if depth==len(faces):keys.append(''.join('.' if u is None else alphabet[u] for u in m));stats['leaves']+=1;return
  A=faces[depth];T=set(A)
  for pat in ns['candidates'](A,m):
   stats['candidate_slots']+=1
   if pat is not None:
    t,s,flip,L=pat;d=lengths[anchor,A[s]]
    if d is not None and (d+t)%2!=1:stats['candidate_parity_rejects']+=1;continue
   stats['compatibility_checks']+=1;r=ns['assignment'](tuple(A),pat)
   if not ns['compatible'](S,m,T,r):continue
   stats['compatible']+=1;merged=tuple(a if a is not None else b for a,b in zip(m,r))
   if not parity(merged):stats['parity_rejects']+=1;continue
   if not scalar(merged):stats['length_rejects']+=1;continue
   rec(depth+1,S|T,merged)
 oldfile=R7/(f'timeout/RAW{stage}-GENERATION.json' if stage<19 else f'initial/degree/scalar-only/SCALAR-ORDERED-{stage}.json')
 old=json.loads(oldfile.read_text());oldkeys=old['keys'];oldcodes=old['codes'];oldstats=PRE['stages'][stage]['statistics'];x,v,y=p['turn'];root=(x,v,y)+(None,)*9;assert parity(root)
 start=time.monotonic();rec(0,{x,v,y},root)
 selected=[];j=0
 for k,key in enumerate(oldkeys):
  if j<len(keys) and key==keys[j]:selected.append(k);j+=1
 assert j==len(keys),(stage,'not an ordered subsequence')
 remaining=collections.Counter(oldcodes[k][0] for k in selected);removed=collections.Counter(c[0] for k,c in enumerate(oldcodes) if k not in set(selected))
 row={'stage':stage,'anchor':anchor,'n':n,'anchor_row_all_some':True,'anchor_row_max':max(anchorrow),'bfs_max':max(bfs.values()),'rank_row_matches_bfs':all(anchorrow[u]==bfs[u] for u in range(n)),'old_stats':oldstats,'new_stats':stats,'remaining_tags':dict(remaining),'removed_tags':dict(removed),'selected_old_leaf_indices':selected,'ordered_keys':keys,'seconds':time.monotonic()-start,'rank_source_sha256':hashlib.sha256(rankfile.read_bytes()).hexdigest(),'old_stream_metadata_sha256':hashlib.sha256(oldfile.read_bytes()).hexdigest()}
 assert keys==json.loads((HERE/f'PARITY-STAGE-{stage:02d}.json').read_text())['ordered_keys']
 reports.append(row);(HERE/f'CP-PARITY-STAGE-{stage:02d}.json').write_text(json.dumps(row,indent=2)+'\n');print(json.dumps({k:row[k] for k in ['stage','anchor_row_max','old_stats','new_stats','remaining_tags','removed_tags','seconds']}),flush=True)
total=lambda name,field:sum(x[name][field] for x in reports)
summary={'status':'UNTRUSTED Python preflight; new generic parity soundness and fresh kernel certificate checks still required','stages':reports,'old_nodes':total('old_stats','nodes'),'new_nodes':total('new_stats','nodes'),'old_candidates':total('old_stats','candidate_slots'),'new_candidates':total('new_stats','candidate_slots'),'old_leaves':total('old_stats','leaves'),'new_leaves':total('new_stats','leaves'),'all_anchor_rows_some':True,'all_new_leaf_keys_are_ordered_subsequences':True,'same_keys_as_parity_only':True,'new_compatibility_checks':total('new_stats','compatibility_checks'),'candidate_parity_rejects':total('new_stats','candidate_parity_rejects')}
(HERE/'CP-PARITY-PREFLIGHT-ALL22.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if k!='stages'}),flush=True)
