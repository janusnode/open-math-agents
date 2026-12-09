"""Independent data-level audit; this is not a Lean exhaustion proof."""
from pathlib import Path
from collections import Counter,deque
import hashlib,json,time
HERE=Path(__file__).resolve().parent
S=HERE/'snapshot-v2'
checked=Counter(); issues=[]
def require(b,msg):
    if not b: raise AssertionError(msg)
def edgeset(es): return {tuple(sorted(e)) for e in es}
def adjacency(es):
    d={}
    for a,b in es:d.setdefault(a,set()).add(b);d.setdefault(b,set()).add(a)
    return d
def cycle_edges(c):return {tuple(sorted((c[i],c[(i+1)%len(c)]))) for i in range(len(c))}
def cycle_ok(c,es,n):return len(c)==n and len(set(c))==n and cycle_edges(c)<=es
def connected_bipartite(adj):
    root=next(iter(adj)); color={root:0};q=deque([root])
    while q:
        a=q.popleft()
        for b in adj[a]:
            if b in color: require(color[a]!=color[b],'odd cycle')
            else:color[b]=1-color[a];q.append(b)
    require(len(color)==len(adj),'disconnected patch: fixed component colors unsafe')
def girth_at_least_12(adj):
    # Every edge closes its shortest alternate path; breadth-first checks
    # avoid relying on the scout's cycle enumeration.
    for a in adj:
        for b in adj[a]:
            if a>b:continue
            q=deque([(a,0)]);seen={a}
            while q:
                u,d=q.popleft()
                if u==b:require(d+1>=12,'short cycle');break
                if d>=10:continue
                for v in adj[u]:
                    if {u,v}=={a,b} or v in seen:continue
                    seen.add(v);q.append((v,d+1))
def matching_solutions(cycles):
    # Independent formulation: each actual C12 has precisely two alternating
    # perfect matchings.  Solve their compatibility at shared vertices.
    states=[{}]
    for c in cycles:
        nxt=[]
        for shift in [0,1]:
            pairs=[(c[(shift+j)%12],c[(shift+j+1)%12]) for j in range(0,12,2)]
            local={a:b for u,v in pairs for a,b in [(u,v),(v,u)]}
            for state in states:
                if all(a not in state or state[a]==b for a,b in local.items()):nxt.append(state|local)
        states=nxt
    return {tuple(sorted(x.items())) for x in states}
def audit_seed(seed,label):
    es=edgeset(seed['edgesList']);adj=adjacency(es)
    require(set(adj)==set(range(len(adj))),label+' noncontiguous old labels')
    require(all(len(x)<=3 for x in adj.values()),label+' degree cap')
    connected_bipartite(adj);girth_at_least_12(adj)
    require(seed['vertices']==len(adj),label+' vertex count')
    require(seed['edges']==len(es),label+' edge count')
    cs=seed['C12'];require(all(cycle_ok(c,es,12) for c in cs),label+' invalid C12')
    require(len({frozenset(c)for c in cs})==len(cs),label+' support duplicate')
    mate={int(a):b for a,b in seed['forcedMate'].items()}
    require(set(mate)==set(adj),label+' incomplete mate table')
    require(all(b in adj[a] and mate.get(b)==a for a,b in mate.items()),label+' non-involutive mate')
    solutions=matching_solutions(cs)
    require(solutions=={tuple(sorted(mate.items()))},label+' forced mate table not uniquely forced by cycle alternation')
    checked['positive_patch_states']+=1
    return es,adj,mate
def get_inputs(name):
    obj=json.loads((S/name).read_text());groups=[obj]if 'residuals'in obj else obj['results']
    return obj,groups
def audit_negative(item,old_es,old_adj,mate,center,known,label):
    es=edgeset(item['edgesList']);adj=adjacency(es);c=item['newCycle'];pat=item['contactPattern'];n=len(old_adj)
    require(old_es<=es,label+' old edge deleted')
    require(cycle_ok(c,es,12),label+' invalid new C12')
    require(es-old_es<=cycle_edges(c),label+' non-cycle new edge')
    require(set(adj)==set(range(len(adj))),label+' fresh labels not canonical')
    require(c[0]==mate[center] and c[1]==center,label+' wrong mate-first orientation')
    require(frozenset(c)not in{frozenset(q)for q in known},label+' support not new')
    require(pat['oldVertexCount']==n,label+' old count mismatch')
    require(pat['oldContacts']==[[i,v]for i,v in enumerate(c)if v<n],label+' old contacts mismatch')
    require(pat['freshPositions']==[i for i,v in enumerate(c)if v>=n],label+' fresh contacts mismatch')
    kind='old-listed'if c[2]in old_adj[center]else('old-unlisted'if c[2]<n else'fresh')
    require(pat['secondPortCase']==kind,label+' second port misclassified')
    for i,a in enumerate(c):
        b=c[(i+1)%12];is_m=i%2==0
        if a<n:require((mate[a]==b)==is_m,label+' old matching phase')
        if b<n:require((mate[b]==a)==is_m,label+' old matching phase')
    require(all(len(x)<=3 for x in adj.values()),label+' degree cap')
    connected_bipartite(adj);girth_at_least_12(adj)
    w=item['witness'];k=w['kind']
    if k.startswith('cycle'):
        size=int(k[5:]);require(size in[16,32],label+' unexpected cycle rejection')
        require(cycle_ok(w['cycle'],es,size),label+' invalid forbidden-cycle witness')
    elif k=='full-turn':
        v=w['vertex'];ns=set(w['neighbors']);require(ns==adj[v]and len(ns)==3,label+' fullturn degree')
        pairs=set()
        for t in w['turnCycles']:
            d=t['cycle'];require(cycle_ok(d,es,12),label+' bad fullturn C12')
            require(v in d,label+' fullturn center missing');i=d.index(v)
            pair=frozenset((d[i-1],d[(i+1)%12]));require(pair==frozenset(t['pair']),label+' fullturn pair mismatch');pairs.add(pair)
        require(len(pairs)==3 and all(x<=ns for x in pairs),label+' not all three turns')
    else:raise AssertionError(label+' unexpected rejection '+k)
    checked['negative_'+k]+=1;checked['secondPort_'+kind]+=1

started=time.monotonic();datasets={n:get_inputs(n) for n in ['stage2-1-2.json','stage2-1-4.json','stage2-3-2.json','incidence-step1.json','incidence-step2.json']}
for name,(data,groups)in datasets.items():
    for gi,g in enumerate(groups):
        for i,seed in enumerate(g.get('residuals',[])):audit_seed(seed,f'{name}:{gi}:{i}')

input_state_count=0
for name in ['incidence-step1.json','incidence-step2.json']:
    data,groups=datasets[name]
    require(data['processedStates']==data['inputStates']==len(groups),name+' incomplete inputs')
    require(not any(g.get('uniformKnownTerminal')for g in groups),name+' hidden terminal')
    require(all(g['completeWithinFiniteEnumerator']for g in groups),name+' capped enumeration')
    aggregate=Counter()
    for gi,g in enumerate(groups):
        file,oldgroup,i=g['ancestry'];old=datasets[file][1][oldgroup]['residuals'][i]
        es,adj,mate=audit_seed(old,f'{name}:input:{gi}')
        require(data['inputBindings'][file]==hashlib.sha256((S/file).read_bytes()).hexdigest(),name+' input hash mismatch')
        require(g['knownSupportFamily']==old['C12'],name+' source family mismatch')
        center=g['center'];counts=Counter(v for c in old['C12']for v in set(c));inc=g['incidence'];k=max(counts.values());m=counts[center]
        require(inc['lowerBoundAtEveryVertex']==k and inc['knownAtCenter']==m and m<k,name+' wrong cardinality gap')
        require(inc['centerDegreeInPatch']==len(adj[center]),name+' wrong center degree')
        require(set(inc['sourceVertices'])=={v for v,cnt in counts.items()if cnt==k},name+' wrong family anchor')
        count=Counter()
        for j,item in enumerate(g['negativeCandidates']):
            audit_negative(item,es,adj,mate,center,old['C12'],f'{name}:{gi}:negative:{j}');count[item['witness']['kind']]+=1
        for r in g['residuals']:
            require(es<=edgeset(r['edgesList']),name+' residual old-edge loss');count['residual']+=1
        require(sum(count.values())==g['counts']['completed_new_C12'],name+' candidate count mismatch')
        require(all(g['counts'].get(k,0)==v for k,v in count.items()),name+' verdict counts mismatch')
        aggregate.update(g['counts']);input_state_count+=1
        checked['center_patch_degree_'+str(len(adj[center]))]+=1
    require(dict(aggregate)==data['counts'],name+' aggregate counts mismatch')
    require(data['remainingStates']==sum(len(g['residuals'])for g in groups),name+' residual count mismatch')

out={'status':'data-level independent audit passed; no kernel exhaustion claim','seconds':time.monotonic()-started,'checked':dict(checked),'input_states_replayed':input_state_count,'source_snapshot':'SNAPSHOT-v2.json','limits':['No proof that an arbitrary ambient theta5 case reaches a displayed stage1 seed.','No Lean proof of canonical-contact DFS coverage or pruning completeness.','No kernel validation of these data-level certificate checks.']}
(HERE/'INDEPENDENT-CHECK.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
