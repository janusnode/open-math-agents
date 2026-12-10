"""Isolated lower-memory candidate; every closed fact is checked afresh in the flat file.

Adapts the closed RowGood design from R10 covered-theta3/split_metadata.py.
The original checked modular sources and first flat candidate stay unchanged.
"""
from pathlib import Path
import hashlib,importlib.util,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OUT=HERE/'rowgood';OUT.mkdir(exist_ok=True)
IDS=[2,11,12,13,14,15,22,23,24,25]
records=[]
for index in IDS:
    path=HERE/f'Seed2RowData{index:02}.lean';source=path.read_text()
    n=int(re.search(r'^def next \(u v : Fin (\d+)\)',source,re.M)[1])
    a=source.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\ntheorem distance_zero')
    b=source.index('theorem oracle_facts',a)
    text=f'''def RowGood (u : Fin {n}) : Prop :=
  (∀ v : Fin {n}, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin {n}, distance u v≤{n}) ∧
  (∀ v : Fin {n}, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin {n}) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

'''
    for u in range(n):
        text+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good{u:02d} : RowGood {u} := by decide
'''
    text+=f'''theorem all_rows : ∀ u : Fin {n}, RowGood u := by
  intro u
  fin_cases u
'''+''.join(f'  · exact row_good{u:02d}\n' for u in range(n))
    text+=f'''theorem distance_zero (u v : Fin {n}) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin {n}) : distance u v≤{n} := (all_rows u).2.1 v
theorem local_step (u v : Fin {n}) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

'''
    changed=source[:a]+text+source[b:]
    target=OUT/path.name;target.write_text(changed)
    records.append(dict(row=index,n=n,original_path=str(path),original_sha256=hashlib.sha256(source.encode()).hexdigest(),
        transformed_path=str(target),transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),
        added_source_bytes=len(changed.encode())-len(source.encode())))
tool=REPO/'.oma/erdos64-round10/stage-h2/flatten_modules.py'
spec=importlib.util.spec_from_file_location('seed_flat',tool);f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
R9=REPO/'.oma/erdos64-round9';IMPL=HERE.parent/'implementation'
dirs=[OUT,HERE,IMPL,*dict.fromkeys((REPO/x['source']).parent for x in json.loads((R9/'NATIVE-DEPENDENCIES.json').read_text())['modules'])]
order=f.dependency_order('Seed2RawSolution',dirs);namespace='R10Seed2Certificate';body,modules=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit='/-! Seed2 missing-coverage closure by janusnode. Source: checked Janus round6 matching theory and round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nwith new positive potential certificates and closed RowGood facts. All finite leaf streams are checked in the Lean kernel. -/\n'
native_parts=['namespace '+namespace+'\n']
for ordinal,path in enumerate(order):
    native_parts.extend(['\nsection\n',f.sanitize_module(path.read_text()),
        'end\n',f'#check ({10000+ordinal} : Nat)\n'])
native_parts.append('\nend '+namespace+'\n')
native='import Mathlib\n\n'+credit+''.join(native_parts)+'\n#print axioms '+namespace+'.StageH4.raw_solution\nset_option pp.all true in\n#check @'+namespace+'.StageH4.raw_solution\n'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H4 :=\n  '+namespace+'.StageH4.raw_solution\n'
proof=OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.lean';proof.parent.mkdir(exist_ok=True)
assert len(site.encode())<=524288,len(site.encode())
proof.write_text(site);(OUT/'Seed2RowGoodStandalone.lean').write_text(native)
# This driver loads no custom modules in the monolith. Parent build paths support
# optional later modular debugging, without overwriting any checked .olean.
driver=(HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,HERE.parent/'build',")
(OUT/'compile_bounded.py').write_text(driver)
report=dict(status='Generated lower-memory candidate, pending fresh standalone/official checks',
    proof_file=str(proof),site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),
    native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),
    prior_candidate_preserved=str(HERE/'FLATTENED-SOURCE.json'),
    closed_facts=sum(r['n'] for r in records),transformations=records,modules=modules,
    native_module_markers=[dict(marker=10000+i,module=p.stem) for i,p in enumerate(order)],
    site_body_sha256=hashlib.sha256(body.encode()).hexdigest(),
    inspiration_source=str(REPO/'.oma/erdos64-round10/covered-theta3/split_metadata.py'),
    flattener_sha256=hashlib.sha256(tool.read_bytes()).hexdigest())
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'modules','transformations'}}))
