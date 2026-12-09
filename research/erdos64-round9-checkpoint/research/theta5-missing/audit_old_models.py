"""Exact Python diagnostics on the five immutable R5 model edge lists.

A full-turn witness is valid for any injective embedding into a cubic graph:
the three distinct displayed neighbors exhaust the ambient neighbors. Under
vertex transitivity it forces all ordered turns globally, contradicting the
missing-coverage regime. This script is not a Lean theorem or a VT completion.
"""
from pathlib import Path
import collections,hashlib,importlib.util,itertools,json,sys
sys.dont_write_bytecode=True

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OLD=ROOT/'erdos64-round5/theta5-scout/checkpoint'
spec=importlib.util.spec_from_file_location('immutable_r5_model_verifier',OLD/'verify_models.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)

def audit(model):
 adj={}
 for u,v in model['edges']:
  adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
 cycles=[list(p)for p in module.simple_cycles(adj).values()if len(p)==12]
 witnesses=[];branches=[]
 for v,ns in sorted(adj.items()):
  if len(ns)!=3:continue
  pairs={}
  for c in cycles:
   if v in c:
    i=c.index(v);pairs.setdefault(tuple(sorted([c[i-1],c[(i+1)%12]])),[]).append(c)
  branch={'vertex':v,'neighbors':sorted(ns),'coveredPairs':[list(k)for k in sorted(pairs)],'pairCounts':{','.join(map(str,k)):len(x)for k,x in sorted(pairs.items())}}
  branches.append(branch)
  if len(pairs)==3:
   witnesses.append({'vertex':v,'neighbors':sorted(ns),'pairCycles':[{'pair':list(k),'cycle':x[0]}for k,x in sorted(pairs.items())]})
 return {'name':model['name'],'vertices':len(adj),'edges':len(model['edges']),'branches':branches,'fullTurnWitnesses':witnesses,'rejectedUnderMissingCoverage':bool(witnesses),'weightedSubdivisionEdges':model['weightedSubdivisionEdges']}

if __name__=='__main__':
 source=OLD/'models.json';models=json.loads(source.read_text())['models']
 result={'status':'Python diagnostic only','source':str(source.relative_to(ROOT.parent)),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'results':[audit(m)for m in models]}
 (HERE/'old-model-full-turn-audit.json').write_text(json.dumps(result,indent=2)+'\n')
 for r in result['results']:
  print(r['name'],'full-turn vertices',[w['vertex']for w in r['fullTurnWitnesses']],'branch pair counts',{b['vertex']:len(b['coveredPairs'])for b in r['branches']})
