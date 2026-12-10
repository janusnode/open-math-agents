"""Untrusted bounded chunk data for the exact retained C3 finite DAG.
Every frontier equality and every suffix checker must be kernel proved.
"""
from pathlib import Path
from collections import Counter
import json,sys
import generate_c3 as G
H=G.HERE
DEPTH={1:4,2:4,3:4,4:4,5:6,6:7,7:7,8:7,9:7}
def contact(m):return G.vec(['none' if i not in m else f'some {m[i]}' for i in range(12)])
def encoded(stream):
 blocks=[]
 for off in range(0,len(stream),64):
  block=stream[off:off+64];blocks.append((len(block),sum(ord(c)*128**j for j,c in enumerate(block))))
 return 'encodedInput '+str(blocks).replace(' ','')
def generate(i):
 data=json.loads((H/f'C3Row{i:02d}-data.json').read_text());row=G.ROWS[i];order=data['faceOrder'];depth=DEPTH[i];n=row['N'];NS=f'C3Split{i:02d}'
 _,_,frontier,_=G.enumerate_row(row,order=order,stop=depth);S=set(row['rootS'])
 for j in order[:depth]:S|=set(row['faces'][j])
 certs={tuple(leaf['contact']):leaf['certificate'] for leaf in data['leaves']}
 chunks=[]
 for j,m in enumerate(frontier):
  _,_,leaves,_=G.enumerate_row(row,order=order[depth:],initial=m,support=S)
  text=''.join(certs[tuple(p.get(k) for k in range(12))] for p in leaves)
  chunks.append(dict(index=j,contact=[m.get(k) for k in range(12)],leafCount=len(leaves),stream=text))
 assert sum(c['leafCount'] for c in chunks)==data['leafCount']
 s=f'import C3Meta{i:02d}\nimport CoveredEnumerationSplit\nimport CoveredEncodedInput\nnamespace {NS}\nopen CoveredContact\nopen OddContact (allNecessaryPrune)\nopen C3Meta{i:02d}\n'
 s+=f'def targets := C3Targets.targets.drop {i+1}\ndef prune := allNecessaryPrune neighbors center lengths\n'
 s+=f'def front := (CoveredContact.faceFunctions faces).take {depth}\ndef back := (CoveredContact.faceFunctions faces).drop {depth}\n'
 s+=f'def support : Finset (Fin {n}) := '+'{'+','.join(map(str,sorted(S)))+'}\n'
 s+=f'def contacts : Fin {len(frontier)} → Fin 12 → Option (Fin {n}) := '+G.vec([contact(m) for m in frontier])+'\n'
 s+=f'def state (i : Fin {len(frontier)}) : CoveredContact.PartialState (Fin {n}) := (support,contacts i)\n'
 s+=f'def frontier : List (CoveredContact.PartialState (Fin {n})) := (List.finRange {len(frontier)}).map state\n'
 s+='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\ntheorem root_prune : prune (S,rootContact portP center portQ)=true := by decide\n'
 s+='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\ntheorem frontier_checked : enumerateStates prune S (rootContact portP center portQ) front=frontier := by decide\n'
 s+='theorem faces_split : front++back=CoveredContact.faceFunctions faces := List.take_append_drop _ _\n'
 s+='#print axioms root_prune\n#print axioms frontier_checked\nend '+NS+'\n'
 (H/f'{NS}.lean').write_text(s)
 groups=[];group=[];weight=0
 for c in chunks:
  if group and (len(group)>=8 or weight+c['leafCount']>50):groups.append(group);group=[];weight=0
  group.append(c);weight+=c['leafCount']
 if group:groups.append(group)
 for k,group in enumerate(groups):
  mod=f'C3Part{i:02d}G{k:02d}';s=f'import {NS}\nnamespace {mod}\nopen CoveredContact {NS}\nopen C3Meta{i:02d} (edges)\n'
  for c in group:
   j=c['index'];s+=f'def input{j:03d} : List Char := {encoded(c["stream"])}\n'
   s+='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\n'
   s+=f'theorem checked{j:03d} : checkEnumeration targets edges prune (state {j}).1 (state {j}).2 back input{j:03d}=some [] := by decide\n'
   s+=f'theorem evidence{j:03d} : EnumerationEvidence targets edges prune (state {j}).1 (state {j}).2 back := enumerationEvidence_of_checked checked{j:03d}\n'
   s+=f'#print axioms checked{j:03d}\n'
  s+='end '+mod+'\n';(H/f'{mod}.lean').write_text(s)
 plan=dict(row=i,prefixDepth=depth,frontierCount=len(frontier),leafCount=sum(c['leafCount'] for c in chunks),groups=[dict(module=f'C3Part{i:02d}G{k:02d}',indices=[c['index'] for c in group],leafCount=sum(c['leafCount'] for c in group)) for k,group in enumerate(groups)],chunks=chunks)
 (H/f'C3Split{i:02d}-plan.json').write_text(json.dumps(plan,indent=2)+'\n')
 # Assemble all concrete suffix facts into the exact global finite evidence.
 s='\n'.join(f'import C3Part{i:02d}G{k:02d}' for k in range(len(groups)))+f'\nimport CoveredEvidenceRow\nnamespace C3Evidence{i:02d}\nopen CoveredContact {NS}\nopen C3Meta{i:02d}\n'
 s+='theorem evidence : EnumerationEvidence targets edges prune S (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by\n'
 s+='  rw [←faces_split]\n  apply enumerationEvidence_split root_prune\n  intro node hm\n  rw [frontier_checked] at hm\n  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm\n  fin_cases j\n'
 for k,group in enumerate(groups):
  for c in group:s+=f'  · exact C3Part{i:02d}G{k:02d}.evidence{c["index"]:03d}\n'
 s+=f'def row : CertifiedEvidenceRow {n} where\n'
 for name in ['edges','bounds','center','portP','portQ','unused','adjP','adjQ','adjUnused','ports_ne','unusedP','unusedQ','S','S_eq','faces','cover','face_miss','neighbors','neighbors_valid','oracle','oracle_valid','lengths','lengths_valid']:s+=f'  {name} := C3Meta{i:02d}.{name}\n'
 s+=f'  targets := {NS}.targets\n  evidence := evidence\n#print axioms evidence\n#print axioms row\nend C3Evidence{i:02d}\n';(H/f'C3Evidence{i:02d}.lean').write_text(s)
 print(json.dumps({k:v for k,v in plan.items() if k!='chunks'}),flush=True)
if __name__=='__main__':
 for a in sys.argv[1:] or list(map(str,range(1,10))):generate(int(a))
