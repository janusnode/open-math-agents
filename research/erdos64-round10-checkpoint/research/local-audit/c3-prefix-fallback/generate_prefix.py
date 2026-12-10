"""Exact row05 two-stage prefix data; every enumeration equality needs Lean.

Uses the owner's unchanged C3Split05Data constants, never the unbuilt old full
prefix proof. All writes are confined to this new fallback directory.
"""
from pathlib import Path
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OWNER=REPO/'.oma/erdos64-round10/covered-theta3'
sys.path.insert(0,str(OWNER))
spec=importlib.util.spec_from_file_location('c3_untrusted_generator',OWNER/'generate_c3.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
row=g.ROWS[5];data=json.loads((OWNER/'C3Row05-data.json').read_text());order=data['faceOrder']
_,_,early,_=g.enumerate_row(row,order=order,stop=2)
support=set(row['rootS'])
for face in order[:2]:support|=set(row['faces'][face])
_,_,original,_=g.enumerate_row(row,order=order,stop=6)
chunks=[]
for contact in early:
    _,_,states,_=g.enumerate_row(row,order=order[2:],stop=4,initial=contact,support=support)
    chunks.append(states)
vec=lambda m:[m.get(i) for i in range(12)]
assert len(early)==3 and [len(c) for c in chunks]==[8,4,4]
assert [vec(m) for c in chunks for m in c]==list(map(vec,original))
plan=json.loads((OWNER/'C3Split05-plan.json').read_text())
assert list(map(vec,original))==[c['contact'] for c in plan['chunks']]
contact_literal=lambda m:g.vec(['none' if i not in m else f'some {m[i]}' for i in range(12)])
imports='import C3Split05Data\nimport CoveredEnumerationSplit\n'
header='namespace C3PrefixFallback05\nopen CoveredContact C3Split05 C3Meta05\n'
s=imports+header
s+='def first := front.take 2\ndef second := front.drop 2\n'
s+='def earlySupport : Finset (Fin 43) := {'+','.join(map(str,sorted(support)))+'}\n'
s+='def earlyContacts : Fin 3 → Fin 12 → Option (Fin 43) := '+g.vec([contact_literal(m) for m in early])+'\n'
s+='def earlyState (i : Fin 3) : PartialState (Fin 43) := (earlySupport,earlyContacts i)\n'
s+='def earlyFrontier : List (PartialState (Fin 43)) := (List.finRange 3).map earlyState\n'
cursor=0
for i,chunk in enumerate(chunks):
    s+=f'def later{i} : List (PartialState (Fin 43)) := ['+','.join('state '+str(j) for j in range(cursor,cursor+len(chunk)))+']\n'
    cursor+=len(chunk)
s+='def later : Fin 3 → List (PartialState (Fin 43)) := ![later0,later1,later2]\n'
s+='theorem front_split : first++second=front := List.take_append_drop _ _\n'
s+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\n'
s+='theorem later_flatten : (List.finRange 3).flatMap later=frontier := by decide\n'
s+='end C3PrefixFallback05\n'
(HERE/'C3Prefix05EarlyData.lean').write_text(s)
fact_header='import C3Prefix05EarlyData\n'+header
opts='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\n'
proposition='enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier'
s=fact_header+opts+f'def early_checked_box : PLift ({proposition}) := ⟨by decide +kernel⟩\n'
s+=f'theorem early_checked : {proposition} := early_checked_box.down\n#print axioms early_checked\nend C3PrefixFallback05\n'
(HERE/'C3Prefix05First.lean').write_text(s)
for i in range(3):
    proposition=f'enumerateStates prune (earlyState {i}).1 (earlyState {i}).2 second=later {i}'
    s=fact_header+opts+f'def later{i:02d}_box : PLift ({proposition}) := ⟨by decide +kernel⟩\n'
    s+=f'theorem later{i:02d}_checked : {proposition} := later{i:02d}_box.down\n#print axioms later{i:02d}_checked\nend C3PrefixFallback05\n'
    (HERE/f'C3Prefix05Later{i:02d}.lean').write_text(s)
s='import C3Prefix05First\n'+''.join(f'import C3Prefix05Later{i:02d}\n' for i in range(3))+header
s+='''theorem full_frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier := by
  have hfull : (fun i : Fin 3 =>
      enumerateStates prune (earlyState i).1 (earlyState i).2 second)=later := by
    funext i
    fin_cases i
    · exact later00_checked
    · exact later01_checked
    · exact later02_checked
  rw [←front_split,enumerateStates_append _ _ _ C3Split05.root_prune,early_checked]
  change ((List.finRange 3).map earlyState).flatMap _=frontier
  rw [List.flatMap_map]
  change (List.finRange 3).flatMap (fun i =>
    enumerateStates prune (earlyState i).1 (earlyState i).2 second)=frontier
  rw [hfull]
  exact later_flatten

#print axioms full_frontier_checked
end C3PrefixFallback05

namespace C3Split05
open CoveredContact C3Meta05
theorem frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier :=
  C3PrefixFallback05.full_frontier_checked
#print axioms frontier_checked
end C3Split05
'''
(HERE/'C3Prefix05Assembly.lean').write_text(s)
driver=(OWNER/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,REPO/'.oma/erdos64-round10/covered-theta3/build',").replace('13500000000','7500000000')
(HERE/'compile_bounded.py').write_text(driver)
sources=[p for p in HERE.glob('C3Prefix*.lean')]
report=dict(status='Generated candidates; each concrete equality and final assembly remain unverified',
    row=5,cut=2,total_front_depth=6,early_support=sorted(support),early_contacts=list(map(vec,early)),
    later_chunk_lengths=list(map(len,chunks)),exact16_state_order=True,
    owner_data_source=str(OWNER/'C3Split05Data.lean'),owner_data_sha256=hashlib.sha256((OWNER/'C3Split05Data.lean').read_bytes()).hexdigest(),
    files=[dict(module=p.stem,bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in sources])
(HERE/'GENERATED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(modules=len(sources),source_bytes=sum(p.stat().st_size for p in sources),early_states=len(early),later_sizes=list(map(len,chunks)))))
