"""Untrusted finite catalogue/relabel utilities; every code needs Lean checking."""
from pathlib import Path
from collections import deque
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ALPH='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'

def graph(edges):
 a={}
 for u,v in edges:a.setdefault(u,set()).add(v);a.setdefault(v,set()).add(u)
 return a

def catalogue():
 rows=[];progress={};full={}
 def add(name,data,source,group,index,native=None):
  item={'id':len(rows),'name':name,'vertexCount':data['vertices'],'edges':data['edgesList'],'source':source,'group':group,'index':index,'nativeGraph':native};rows.append(item);return item['id']
 first=[r for r in json.loads((HERE/'stage1.json').read_text())['results']if not r['rejection']]
 for r in first:
  ij=str(r['i'])+'-'+str(r['j']);add('prefix-'+ij,r,'stage1.json',0,0,'ThetaFiveMissing.InitialPatches.Prefix'+str(r['i'])+str(r['j'])+'.graph')
 for f in sorted(HERE.glob('stage2-*.json')):
  if f.name=='stage2-negative-witnesses.json':continue
  d=json.loads(f.read_text())
  if 'residuals'not in d:continue
  for j,r in enumerate(d['residuals']):progress[f.name,0,j]=add(f.stem+'-'+str(j),r,f.name,0,j)
 inc=json.loads((HERE/'incidence-step1.json').read_text())
 for i,g in enumerate(inc['results']):
  for j,r in enumerate(g['residuals']):progress['incidence-step1.json',i,j]=add('incidence1-'+str(i)+'-'+str(j),r,'incidence-step1.json',i,j)
 index=json.loads((HERE/'RemainingLeafCertificates-index.json').read_text())['leaves']
 for i,g in enumerate(inc['results']):
  for j,r in enumerate(g['negativeCandidates']):
   if r['witness']['kind']!='full-turn':continue
   native=next(x['leaf']for x in index if x['source']=='incidence-step1.json'and x['sourceGroup']==i and x['sourceCandidate']==j)
   d={'vertices':max(x for e in r['edgesList']for x in e)+1,'edgesList':r['edgesList']}
   full[i,j]=add('full-turn-'+str(i)+'-'+str(j),d,'incidence-step1.json',i,j,'ThetaFiveMissing.RemainingLeafCertificates.'+native+'.graph')
 assert len(rows)==29
 return rows,progress,full

def fresh_paths(edges,base_n):
 a=graph(edges);fresh=set(a)-set(range(base_n));out={}
 while fresh:
  todo=[min(fresh)];component=set(todo);fresh.remove(todo[0])
  for v in todo:
   for w in a[v]&fresh:fresh.remove(w);component.add(w);todo.append(w)
  boundary=sorted({w for v in component for w in a[v]if w<base_n})
  if len(boundary)!=2:continue
  start,end=boundary;chain=[start,next(w for w in a[start]if w in component)]
  while chain[-1]>=base_n:chain.append(next(w for w in a[chain[-1]]if w!=chain[-2]))
  assert chain[-1]==end and set(chain[1:-1])==component
  key=(start,end,len(chain)-1);assert key not in out;out[key]=chain
 return out

def next_codes(target,source_edges,base_n):
 if target['vertexCount']<base_n:return None
 source=graph(source_edges);t=graph(target['edges'])
 if not set(range(base_n))<=set(t):return None
 mapping={v:v for v in range(base_n)};tp=fresh_paths(target['edges'],base_n);sp=fresh_paths(source_edges,base_n)
 for key,path in tp.items():
  if key not in sp:return None
  for a,b in zip(path,sp[key]):
   if a in mapping and mapping[a]!=b:return None
   mapping[a]=b
 if len(mapping)!=target['vertexCount']or len(set(mapping.values()))!=len(mapping):return None
 if any(mapping[v]not in source.get(mapping[u],set())for u,v in target['edges']):return None
 return[mapping[v]for v in range(target['vertexCount'])]

def digits(values):
 assert all(0<=v<64 for v in values)
 return''.join(ALPH[v]for v in values)

def bad_code(w):
 kind=w['kind']
 if kind=='degree4':return'D'+digits([w['vertex'],*w['neighbors']])
 if kind.startswith('cycle'):
  c=w['cycle'];n=len(c);tag='C'if n in[16,32]else('O'if n%2 else'S')
  return tag+digits([n,*c])
 return None
