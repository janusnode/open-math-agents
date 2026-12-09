#!/usr/bin/env python3
"""Emit literal positive phase certificates; Python output is checked by Lean."""
import json, hashlib, pathlib, re
HERE=pathlib.Path(__file__).resolve().parent
SRC=HERE.parents[1]/'theta5-missing'/'FacePhaseConstraints.json'
rows=json.loads(SRC.read_text())
vec=lambda xs:'!['+','.join(map(str,xs))+']'
lines=['import OddPhaseLabels','/-! Literal finite matching-phase constraints from the row catalogue.\nEach shared label and unique compatible assignment is kernel checked below.\nThe JSON and Python are data generation only; actual-graph use additionally\nrequires an explicit injective-label binding to the recorded cycle copies. -/',
'namespace OddContact.RowPhaseCertificatesFast','open Fin.NatCast','set_option maxRecDepth 100000','set_option maxHeartbeats 8000000','']
manifest=[]
for row in rows:
    name='R_'+row['case'].replace('-','_'); k=len(row['faceOrder'])
    lines += [f'namespace {name}',f'-- Source: {row["source"]}; SHA256 {row["source_sha256"]}',f'def faces : Fin {k} → Fin 12 → ℕ := '+vec([vec(v) for v in row['faceOrder']]),f'def constraints : List (PhaseConstraint {k}) := ['+','.join('('+','.join(map(str,c))+')' for c in row['constraints'])+']',f'def stored : Fin {k} → Fin 2 := '+vec(row['storedPhases']),
    'theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by\n  intro c hc\n  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc\n  rcases hc with '+ ' | '.join(['rfl']*len(row['constraints'])) + (' <;> unfold SharedPhaseConstraint <;> decide' if len(row['constraints'])>1 else '\n  unfold SharedPhaseConstraint\n  decide')]
    relations=[]; proofs={}
    for q,(a,i,b,j) in enumerate(row['constraints']):
        pred=lambda face,x,at:face[(at+(1 if at%2==x else 11))%12]
        ok=[(x,y) for x in (0,1) for y in (0,1) if pred(row['faceOrder'][a],x,i)==pred(row['faceOrder'][b],y,j)]
        single=len(ok)==1
        if not single: assert ok==[(0,0),(1,1)],ok
        concl=f'x={ok[0][0]} ∧ y={ok[0][1]}' if single else 'x=y'
        lines += [f'private theorem force{q} : ∀ x y : Fin 2,',f'    phaseNeighbor (faces {a}) x {i}=phaseNeighbor (faces {b}) y {j} → {concl} := by\n  decide']
        relations.append((q,a,i,b,j,single))
        if single:
            proofs.setdefault(a,f'forced{q}.1');proofs.setdefault(b,f'forced{q}.2')
    body=['  intro sigma hs']
    for q,a,i,b,j,single in relations:
        body += [f'  have match{q} : phaseNeighbor (faces {a}) (sigma {a}) {i}=',f'      phaseNeighbor (faces {b}) (sigma {b}) {j} :=',f'    of_decide_eq_true (List.all_eq_true.mp hs ({a},{i},{b},{j}) (by decide))',f'  have forced{q} := force{q} (sigma {a}) (sigma {b}) match{q}']
    for q,a,i,b,j,single in relations:
        if not single:
            if a in proofs and b not in proofs: proofs[b]=f'forced{q}.symm.trans ({proofs[a]})'
            elif b in proofs and a not in proofs: proofs[a]=f'forced{q}.trans ({proofs[b]})'
    assert len(proofs)==k,(name,proofs)
    body += ['  funext a','  fin_cases a']+[f'  · exact {proofs[a]}' for a in range(k)]
    lines += [f'theorem unique : ∀ sigma : Fin {k} → Fin 2,\n    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by',*body,f'end {name}','']
    manifest.append({'case':row['case'],'namespace':'OddContact.RowPhaseCertificates.'+name,'source':row['source'],'source_sha256':row['source_sha256'],'face_count':k,'constraint_count':len(row['constraints'])})
lines += ['#print axioms R_incidence2_9.unique','#print axioms R_stage2_1_2.unique','end OddContact.RowPhaseCertificatesFast','']
output=HERE/'RowPhaseCertificatesFast.lean';output.write_text('\n'.join(lines))
(HERE/'RowPhaseCertificatesFast.bindings.json').write_text(json.dumps({'input':str(SRC),'input_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'output_sha256':hashlib.sha256(output.read_bytes()).hexdigest(),'rows':manifest},indent=2)+'\n')
print(output.name,output.stat().st_size,len(rows))
