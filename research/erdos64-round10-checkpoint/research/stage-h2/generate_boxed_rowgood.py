"""Isolated synchronous proof-data candidate; all originals remain unchanged.

PLift boxes are ordinary checked data definitions. Their propositions and the
original oracle interfaces are unchanged. Fresh full checking is mandatory.
"""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
OUT = HERE / 'boxed-rowgood'
OUT.mkdir(exist_ok=True)
records = []
for index in [3, 4, 5, 6, 16, 17]:
    path = HERE / f'Seed0Row{index:02}Data.lean'
    source = path.read_text()
    n = int(re.search(r'^def next \(u v : Fin (\d+)\)', source, re.M)[1])
    a = source.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\ntheorem distance_zero')
    b = source.index('theorem oracle_facts', a)
    text = f'''def RowGood (u : Fin {n}) : Prop :=
  (∀ v : Fin {n}, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin {n}, distance u v≤{n}) ∧
  (∀ v : Fin {n}, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin {n}) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance
'''
    for u in range(n):
        text += f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b{u:02} : PLift (RowGood {u}) := ⟨by decide +kernel⟩
'''
    text += f'''theorem all_rows : ∀ u : Fin {n}, RowGood u := by
  intro u
  fin_cases u
''' + ''.join(f'  · exact b{u:02}.down\n' for u in range(n))
    text += f'''theorem distance_zero (u v : Fin {n}) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin {n}) : distance u v≤{n} := (all_rows u).2.1 v
theorem local_step (u v : Fin {n}) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

'''
    changed = source[:a] + text + source[b:]
    target = OUT / path.name
    target.write_text(changed)
    records.append(dict(row=index, n=n, original_path=str(path), original_sha256=hashlib.sha256(source.encode()).hexdigest(),
        transformed_path=str(target), transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),
        added_source_bytes=len(changed.encode())-len(source.encode())))
tool = HERE / 'flatten_modules.py'
spec = importlib.util.spec_from_file_location('seed0_flat', tool)
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
R9 = REPO / '.oma/erdos64-round9'
# Seed0 additionally uses the original 26-vertex prefix row. Its four large
# closed checks need the same synchronous data treatment as the new row facts.
prefix_path = R9/'theta5-missing/RowPrefix12Data.lean'
prefix_original = prefix_path.read_text()
prefix_source = prefix_original
prefix_boxes = []
for name in ['neighbors_valid', 'oracle_valid', 'stream9_exact', 'stream14_exact']:
    pattern = r'^theorem '+name+r' : (.*?) := by decide$'
    match = re.search(pattern, prefix_source, re.M)
    assert match, name
    prop = match[1]
    replacement = 'def '+name+'_box : PLift ('+prop+') := ⟨by decide +kernel⟩\n'+'theorem '+name+' : '+prop+' := '+name+'_box.down'
    prefix_source = prefix_source[:match.start()]+replacement+prefix_source[match.end():]
    prefix_boxes.append(name)
(OUT/'RowPrefix12Data.lean').write_text(prefix_source)
prefix_record = dict(original_path=str(prefix_path), original_sha256=hashlib.sha256(prefix_original.encode()).hexdigest(), transformed_path=str(OUT/'RowPrefix12Data.lean'), transformed_sha256=hashlib.sha256(prefix_source.encode()).hexdigest(), boxed_checks=prefix_boxes, added_source_bytes=len(prefix_source.encode())-len(prefix_original.encode()))
dirs = [OUT, HERE, R9/'theta3/odd-contacts', R9/'old-or-fresh', R9/'theta5-missing', R9/'odd-witness/leaf', R9/'odd-witness', R9/'turn-bridge/incidence', REPO/'.oma/erdos64-round6/theta3']
order = f.dependency_order('Seed0Closure', dirs)
namespace = 'R10Seed0Certificate'
body, modules = f.flattened_body(order, namespace)
module = 'R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit = '/-! Seed0 closure by janusnode. Source: checked round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nand Janus round6 matching theory. Numeric data are checked in the Lean kernel.\nClosed per-label path metadata use ordinary PLift proof-data boxes. -/\n'
native = 'import Mathlib\n\n'+credit+body+'\ntheorem Seed0StandaloneAudit : '+namespace+'.StageH2.RawH2 :=\n  '+namespace+'.StageH2.raw_h2\n#print axioms Seed0StandaloneAudit\n'
site = 'import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H2 :=\n  '+namespace+'.StageH2.raw_h2\n'
proof = OUT / 'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H2.lean'
proof.parent.mkdir(exist_ok=True)
assert len(site.encode()) <= 524288, len(site.encode())
proof.write_text(site)
(HERE/'Seed0BoxedStandalone.lean').write_text(native)
report = dict(status='Generated synchronous per-label metadata candidate; no fresh full-check claim',
    proof_file=str(proof),site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),
    native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),
    boxed_label_facts=sum(r['n'] for r in records),prefix_transformation=prefix_record,transformations=records,modules=modules,
    original_candidate_preserved=str(HERE/'experiments/monolithic-metadata-v1/MANIFEST.json'),
    flattener_sha256=hashlib.sha256(tool.read_bytes()).hexdigest())
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'modules','transformations'}}))
