#!/usr/bin/env python3
"""Read the emitted labelled Lean certificates and check arithmetic and counts.
Run with Python 3.10+ at the packet root. No generated intermediates
or Lean installation are needed. This is a cross-check for the accompanying
exposition. The Lean kernel verifies all theorem applications and geometry.
"""
from collections import Counter
from itertools import permutations,combinations,product
from functools import lru_cache
from pathlib import Path
import json,re
DIR=Path(__file__).resolve().parent/'lean'
def source(n):return (DIR/(n+'.lean')).read_text()
def text(w):return ''.join('abc'[int(c)] for c in w[1:-1].split(','))
def parse():
 nodes={};rows={}
 for file in [*DIR.glob('G22Block*.lean'),DIR/'G22Check.lean']:
  for i,d,k,w,proof in re.findall(r'theorem block(\d+) : Verified \(resolve (\w+)\) \w+ (\d+) (\[.*\]) :=\n  (.*)',file.read_text()):
   i=int(i);assert i not in nodes
   nodes[i]=(int(d=='true'),int(k),text(w),proof)
 for file in DIR.glob('G22Rows*.lean'):
  for d,i,v,w,proof in re.findall(r'theorem c(\d)_(\d+) : Covered (\w+) (\[.*\]) :=\n  (.*)',file.read_text()):
   assert int(d)==int(v=='true')
   key=(int(d),int(i));assert key not in rows
   rows[key]=(text(w),proof)
 roots=list(map(int,re.findall(r'· exact block(\d+)',source('G22Check'))))
 entries=source('G22Survivors').split('def survivors :')[1].split('def resolve')[0]
 table=[list(map(text,re.findall(r'\[[012,]+\]',part))) for part in entries.split('=>')[1:]]
 assert len(table)==2 and len(roots)==6
 return nodes,rows,roots,table
def rol(w,n):
 n%=len(w) or 1
 return w[n:]+w[:n]
@lru_cache(None)
def permissible(x,y,gap):
 # Direct enumeration of the necessary geometric conditions in ContactSpec.
 # This deliberately does not use the slack bounds or Lean's testContacts loop.
 def valid(n):return n>=22 and n%2==0 and n!=32
 def check(p,q,t,u):
  for r,s in product((0,1),repeat=2):
   b=(22-x-p-t if r else p)+(22-y-q-t if s else q)+(0 if (r==s)==u else t)
   e=gap+r*x+s*y
   if not (valid(b+e) and valid(b+22-e)):return False
  return True
 return [(p,q,t,u) for t in range(1,12) if t!=6 for p in range(1,22-x-t)
         for q in range(1,22-y-t) for u in [False,True] if check(p,q,t,u)]
def audit(d,nodes,rows,roots,table,visited):
 bar=dict(zip('abc',['abc','acb'][d]))
 perms=[''.join(p) for p in permutations('abc') if not d or p[0]=='a']
 def inv(w):return ''.join(bar[c] for c in reversed(w))
 def orient(w,z,n):
  return ''.join(w[(z+i)%22] if z<22 else bar[w[(z-i)%22]] for i in range(n))
 def free(w):
  r=[]
  for x in w:
   if r and bar[x]==r[-1]:r.pop()
   else:r.append(x)
  return ''.join(r)
 def mult(seed,z):
  v=seed;ops=[]
  for i in range(4):
   a=(z>>(13*i))%8192
   if not a:continue
   q=a-1;u=q//2%44
   left=rol(inv(v) if q%2 else v,q//88)
   right=rol(inv(seed) if u>=22 else seed,u%22)
   raw=free(left+right)
   v=free(rol(raw,len(raw)//2))
   ops.append([a,left,right,v])
  assert 0<len(v)<22 or (len(v)==32 and bar[v[-1]]!=v[0])
  return v,ops
 def star(w,code):
  i=code%22;tags=[code//22%44,code//968%44,code//42592%44]
  x=code//1874048%11+1;y=code//20614528%11+1
  g=code//226759808%8+1;h=code//1814078464%8+1
  widths=[x,y,12-x-y];gaps=[g,h,10-g-h]
  verify(w,i,widths,gaps,tags)
  return dict(word=w,code=code,start=i,tags=tags,widths=widths,gaps=gaps)
 contacts=Counter()
 def sweep(w,v,code):
  used=0
  for k in range(4):
   z=(code>>(16*k))%65536
   if z==0:continue
   z-=1;used+=1
   vt=v if z%8>=4 else w
   left=rol(inv(v) if z%2 else v,z//512)
   right=rol(inv(vt) if z%4>=2 else vt,(z//8)%64)
   raw=free(left+right)
   v=free(rol(raw,len(raw)//2))
  assert free(v)==v and (0<len(v)<22 or (len(v)==32 and bar[v[-1]]!=v[0]))
  contacts['product_steps']+=used
 def checkpair(w,B,C,plan,kind):
  flip,codes=plan
  if flip:B,C=C,B
  i,x,m=B;j,y,n=C
  gap=(j-i-x)%22
  assert 0<gap and x+y+gap<22
  contacts[kind+'_pairs']+=1
  for p,q,t,u in permissible(x,y,gap):
   contacts[kind+'_potential']+=1
   r=q if u else q+t
   v=rol(inv(n),q) if u else rol(n,-r)
   if m[x+p-1]==v[-1] or m[x+p+t]==v[t] or m[x+p:x+p+t]!=v[:t]:continue
   assert kind=='board'
   contacts['board_need_products']+=1
   key=int(u)+2*(p+22*(q+22*t))
   c=next((code//16384 for code in codes if code%16384==key),0)
   rel=m[x:x+p]+n[-r:]+inv(rol(w,i+x)[:gap])
   sweep(w,rel,c)
 def verify(w,i,widths,gaps,tags,plans=None,other=None):
  arcs=[]

  assert all(1<=x<=11 for x in widths) and min(gaps)>0 and sum(widths+gaps)==22
  assert 22+22*len(tags)-2*sum(widths) in [64,128]
  for x,g,a in zip(widths,gaps,tags):
   assert a<44 or other
   u,v=rol(w,i),orient(other,a-44,22) if a>=44 else orient(w,a,22)
   arcs.append((i,x,v))
   assert u[:x]==v[:x] and u[-1]!=v[-1] and u[x]!=v[x]
   i=(i+x+g)%22
  if plans is None:
   assert len(arcs)==3
   for B,C in zip(arcs,arcs[1:]+arcs[:1]):checkpair(w,B,C,(False,[]),'mixed' if other else 'star')
  else:
   assert len(plans)==len(arcs)*(len(arcs)-1)//2
   for (B,C),plan in zip(combinations(arcs,2),plans):checkpair(w,B,C,plan,'board')
 counts=Counter();weights=Counter();depths=Counter();lengths=Counter();examples={};chosen=set();indices=set()
 sizes=[];forks=0;joins=0
 def leaf(w,q):
  n=len(w)
  z=q//4
  if q%4==0:
   a=z%44;r=z//44%6;k=z//264%22
   p=perms[r if not d else int(r!=0)]
   v=orient(w,a,k+1).translate(str.maketrans('abc',p))
   assert k<n and v[:k]==w[:k] and v[k]<w[k]
   return 'earlier'
  if q%4==1:
   u,v=orient(w,z%44,8),orient(w,z//44,8)
   assert u[0]!=v[0] and u[1:7]==v[1:7] and u[-1]!=v[-1]
   return 'overlap'
  assert n==22 and q%4==2
  if bar[w[-1]]==w[0]:return 'backtrack'
  assert w not in chosen
  chosen.add(w)
  if z%4==0:
   v,ops=mult(w,z//4)
   depths[len(ops)]+=1;lengths[len(v)]+=1
   if len(v)==32 and len(ops)==2:
    examples.setdefault('two_products',dict(seed=w,code=z//4,steps=ops))
   if len(v)<22 and len(ops)==1:
    examples.setdefault('short_relation',dict(seed=w,code=z//4,steps=ops))
   return 'product'
  if z%4==1:
   ex=star(w,z//4)
   examples.setdefault('star',ex)
   return 'star'
  assert table[z//4]==w and z//4 not in indices
  indices.add(z//4)
  return 'residual'
 def walk(w,q):
  nonlocal forks
  if q%4==3:
   forks+=1
   assert len(w)<22
   m=q//4%65536
   a,b='abc'.replace(bar[w[-1]],'')
   walk(w+a,(q>>18)% (1<<m));walk(w+b,q>>(18+m));return
  tag=leaf(w,q);counts[tag]+=1;weights[tag]+=1<<(22-len(w))
 def visit(w,i):
  nonlocal joins
  assert i not in visited
  visited.add(i)
  t,k,u,proof=nodes[i]
  assert t==d and len(w)+k==22 and u==w
  if proof.startswith('.fork'):
   joins+=1
   a,b='abc'.replace(bar[w[-1]],'')
   g,h=map(int,re.findall(r'block(\d+)',proof))
   visit(w+a,g);visit(w+b,h);return
  q=int(re.search(r'0x[0-9a-f]+',proof)[0],16)
  sizes.append(q.bit_length())
  walk(w,q)
 for c,i in zip('abc',roots):visit(c,i)
 assert len(indices)==len(table)
 assert sum(weights.values())==3*2**21
 assert forks+joins+3==sum(counts.values())
 residual=Counter();kept=[]
 for i,w in enumerate(table):
  u,p=rows[(d,i)];assert w==u
  if p.startswith('.inl'):
   residual['kept']+=1;kept.append(w);continue
  n=3 if p.startswith('.inr (.inl') else 6
  raw=p.split('⟨⟨')[1].split('(')[0].rstrip(',')
  start,*zs=map(int,raw.split(','))
  tags,xs,gs=zs[::3],zs[1::3],zs[2::3]
  assert len(tags)==n
  plans=[(e=='true',[int(j) for j in vals.split(',') if j]) for e,vals in re.findall(r'\((true|false),\[([0-9,]*)\]\)',p)]
  verify(w,start,xs,gs,tags,plans)
  residual['board'+str(n)]+=1
  examples.setdefault('board'+str(n),dict(word=w,start=start,tags=tags,widths=xs,gaps=gs))
 if d==0:
  used=set()
  for idx in range(3):
   parts=re.findall(r'Tested (\[.*?\]) v :=\s+scan_sound \(zs:=\[(.*?)\]',source('G22CrossCheck'+str(idx)))
   w=text(parts[0][0]);used.add(w)
   assert w in kept and all(text(u)==w for u,_ in parts)
   packs=[int(pack,16) for _,chunk in parts for pack in chunk.split(',')]
   assert len(packs)==len(table)-1
   for seed,pack in zip(table[1:],packs):
    for r,p in enumerate(perms):
     v=seed.translate(str.maketrans('abc',p))
     code=(pack>>(40*r))%(1<<40)
     if code==0:
      assert all((v[i]=='a')!=(v[i-1]=='a') for i in range(22))
      contacts['already_alternating']+=1
      continue
     contacts['mixed_stars']+=1
     i=code%22;tags=[code//22%88,code//1936%88,code//170368%88]
     x=code//14992384%11+1;y=code//164916224%11+1
     g=code//1814078464%8+1;h=code//14512627712%8+1
     verify(w,i,[x,y,12-x-y],[g,h,10-g-h],tags,other=v)
  assert len(used)==3
 return dict(mode=['involutions','paired'][d],contacts=contacts,raw_words=3*2**21,encoded_blocks=len(sizes),
             encoded_bits=sum(sizes),max_block_bits=max(sizes),lean_forks=joins,inner_forks=forks,
             leaves=sum(counts.values()),terminals=counts,weighted_words=weights,
             candidates=len(chosen),product_depth=depths,product_lengths=lengths,
             residual=residual,kept=kept,examples=examples)
def main():
 nodes,rows,roots,tables=parse();visited=set()
 report=[audit(d,nodes,rows,roots[3*d:3*d+3],tables[d],visited) for d in [0,1]]
 assert len(visited)==len(nodes) and len(rows)==sum(map(len,tables))
 print(json.dumps(report,indent=2,sort_keys=True))
if __name__=='__main__': main()
