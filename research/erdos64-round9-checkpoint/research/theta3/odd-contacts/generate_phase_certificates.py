#!/usr/bin/env python3
"""Emit literal positive phase certificates; Python output is checked by Lean."""
import json, hashlib, pathlib, re
HERE=pathlib.Path(__file__).resolve().parent
SRC=HERE.parents[1]/'theta5-missing'/'FacePhaseConstraints.json'
rows=json.loads(SRC.read_text())
vec=lambda xs:'!['+','.join(map(str,xs))+']'
lines=['import OddPhaseLabels','/-! Literal finite matching-phase constraints from the row catalogue.\nEach shared label and unique compatible assignment is kernel checked below.\nThe JSON and Python are data generation only; actual-graph use additionally\nrequires an explicit injective-label binding to the recorded cycle copies. -/',
'namespace OddContact.RowPhaseCertificates','open Fin.NatCast','set_option maxRecDepth 100000','set_option maxHeartbeats 8000000','']
manifest=[]
for row in rows:
    name='R_'+row['case'].replace('-','_'); k=len(row['faceOrder'])
    lines += [f'namespace {name}',f'-- Source: {row["source"]}; SHA256 {row["source_sha256"]}',f'def faces : Fin {k} → Fin 12 → ℕ := '+vec([vec(v) for v in row['faceOrder']]),f'def constraints : List (PhaseConstraint {k}) := ['+','.join('('+','.join(map(str,c))+')' for c in row['constraints'])+']',f'def stored : Fin {k} → Fin 2 := '+vec(row['storedPhases']),
    'theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by\n  unfold SharedPhaseConstraint\n  decide',
    f'theorem unique : ∀ sigma : Fin {k} → Fin 2,\n    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by\n  decide',
    f'end {name}','']
    manifest.append({'case':row['case'],'namespace':'OddContact.RowPhaseCertificates.'+name,'source':row['source'],'source_sha256':row['source_sha256'],'face_count':k,'constraint_count':len(row['constraints'])})
lines += ['#print axioms R_incidence2_9.unique','#print axioms R_stage2_1_2.unique','end OddContact.RowPhaseCertificates','']
output=HERE/'RowPhaseCertificates.lean';output.write_text('\n'.join(lines))
(HERE/'RowPhaseCertificates.bindings.json').write_text(json.dumps({'input':str(SRC),'input_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'output_sha256':hashlib.sha256(output.read_bytes()).hexdigest(),'rows':manifest},indent=2)+'\n')
print(output.name,output.stat().st_size,len(rows))
