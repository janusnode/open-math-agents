from pathlib import Path
from itertools import product
import json,hashlib
p=Path(__file__).resolve().parent
rows=[]
for f in sorted(p.glob('facesl-*.json')):
 d=json.loads(f.read_text());faces=d['leaves'][0]['faceOrder']
 mate={int(u):v for u,v in d['seedMate'].items()}
 stored=tuple(0 if mate[c[0]]==c[1] else 1 for c in faces)
 assignments=list(product([0,1],repeat=len(faces)))
 def holds(c,s):
  a,i,b,j=c
  return faces[a][(i+1 if i%2==s[a] else i+11)%12]==faces[b][(j+1 if j%2==s[b] else j+11)%12]
 candidates=[(a,i,b,j)for a in range(len(faces))for b in range(a+1,len(faces))for i,u in enumerate(faces[a])for j,v in enumerate(faces[b])if u==v]
 assert all(holds(c,stored)for c in candidates)
 left=assignments;chosen=[]
 while len(left)>1:
  c=min(candidates,key=lambda c:sum(holds(c,s)for s in left))
  nxt=[s for s in left if holds(c,s)];assert len(nxt)<len(left)
  chosen.append(c);left=nxt
 for c in chosen[:]:
  rest=[x for x in chosen if x!=c]
  if sum(all(holds(x,s)for x in rest)for s in assignments)==1:chosen=rest
 assert[s for s in assignments if all(holds(c,s)for c in chosen)]==[stored]
 rows.append({'case':d['case'],'source':f.name,'source_sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'faceOrder':faces,'storedPhases':stored,'constraints':chosen,'uniqueAmongAssignments':len(assignments),'meaning':'(a,i,b,j): SharedPhaseConstraint; phaseNeighbor on both faces agrees.'})
 print(d['case'],'k',len(faces),'constraints',chosen,'phases',stored)
(p/'FacePhaseConstraints.json').write_text(json.dumps(rows,indent=2)+'\n')
