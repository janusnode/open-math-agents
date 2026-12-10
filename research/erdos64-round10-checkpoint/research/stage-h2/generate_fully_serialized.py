"""Serialize the remaining large closed checks; preserve exact public types.

The already checked modular sources and first boxed candidate remain unchanged.
This uses the same PLift leaf-data pattern as the sibling seed2 packaging.
"""
from pathlib import Path
import hashlib, importlib.util, json, re, shutil, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
OLD = HERE/'boxed-rowgood'
OUT = HERE/'fully-serialized'
OUT.mkdir(exist_ok=True)
records = []
for index in [3,4,5,6,16,17]:
    path = OLD/f'Seed0Row{index:02}Data.lean'
    source = path.read_text()
    def typed_box(m):
        name, prop = m.groups()
        return f'def {name}_box : PLift ({prop}) := ⟨by decide +kernel⟩\n'+f'theorem {name} : {prop} := {name}_box.down'
    changed, boxes = re.subn(r'^theorem (neighbors_valid|stream\d+_exact) : (.*?) := by decide$',typed_box,source,flags=re.M)
    assert boxes == 3, (index, boxes)
    changed, leaves = re.subn(r'^theorem (leaves\d+_checked) : (foldStates .*?) := by decide$',lambda m:f'def {m[1]} : PLift ({m[2]}) := ⟨by decide +kernel⟩',changed,flags=re.M|re.S)
    assert leaves == 2, (index, leaves)
    changed, projections = re.subn(r'exact (leaves\d+_checked)(?!\.down)',r'exact \1.down',changed)
    assert projections == 2, (index, projections)
    target = OUT/path.name
    target.write_text(changed)
    records.append(dict(row=index,original_path=str(path),original_sha256=hashlib.sha256(source.encode()).hexdigest(),transformed_path=str(target),transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),neighbor_stream_boxes=boxes,leaf_boxes=leaves,added_source_bytes=len(changed.encode())-len(source.encode())))
# The original prefix metadata's four boxes are already in the boxed variant.
shutil.copyfile(OLD/'RowPrefix12Data.lean',OUT/'RowPrefix12Data.lean')
path = HERE/'Seed0PrefixPackets.lean'
source = path.read_text()
changed, leaves = re.subn(r'^theorem (leaves\d+_checked) : (foldStates .*?) := by decide$',lambda m:f'def {m[1]} : PLift ({m[2]}) := ⟨by decide +kernel⟩',source,flags=re.M|re.S)
assert leaves == 2, leaves
changed, projections = re.subn(r'exact (leaves\d+_checked)(?!\.down)',r'exact \1.down',changed)
assert projections == 2, projections
(OUT/path.name).write_text(changed)
prefix = dict(original_path=str(path),original_sha256=hashlib.sha256(source.encode()).hexdigest(),transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),leaf_boxes=leaves)
# PrefixActual also consumes the finite prefix leaves directly (besides the
# public enumeration wrappers). Project those two ordinary proof-data boxes.
actual_path = HERE/'Seed0PrefixActual.lean'
actual_original = actual_path.read_text()
actual_source = actual_original
for port in [9,14]:
    old = f'StageH2.PrefixPackets.leaves{port}_checked'
    assert actual_source.count(old) == 1, port
    actual_source = actual_source.replace(old,old+'.down')
(OUT/'Seed0PrefixActual.lean').write_text(actual_source)
actual_record = dict(original_path=str(actual_path),original_sha256=hashlib.sha256(actual_original.encode()).hexdigest(),transformed_sha256=hashlib.sha256(actual_source.encode()).hexdigest(),projection_repairs=2)
spec = importlib.util.spec_from_file_location('seed0_flat',HERE/'flatten_modules.py')
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
R9 = REPO/'.oma/erdos64-round9'
dirs = [OUT,HERE,R9/'theta3/odd-contacts',R9/'old-or-fresh',R9/'theta5-missing',R9/'odd-witness/leaf',R9/'odd-witness',R9/'turn-bridge/incidence',REPO/'.oma/erdos64-round6/theta3']
order = f.dependency_order('Seed0Closure',dirs)
namespace = 'R10Seed0Certificate'
body, modules = f.flattened_body(order,namespace)
module = 'R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit = '/-! Seed0 closure by janusnode. Source: checked round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nand Janus round6 matching theory. Positive potential metadata and finite leaf\nstreams are checked in the Lean kernel using ordinary PLift proof-data boxes. -/\n'
native = 'import Mathlib\n\n'+credit+body+'\ntheorem Seed0StandaloneAudit : '+namespace+'.StageH2.RawH2 :=\n  '+namespace+'.StageH2.raw_h2\n#print axioms Seed0StandaloneAudit\n'
site = 'import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H2 :=\n  '+namespace+'.StageH2.raw_h2\n'
proof = OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H2.lean'
proof.parent.mkdir(exist_ok=True)
assert len(site.encode()) <= 524288,len(site.encode())
proof.write_text(site)
(HERE/'Seed0FullySerializedStandalone.lean').write_text(native)
report = dict(status='Generated fully serialized candidate; fresh native and official checks required',proof_file=str(proof),site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),metadata_boxes=202,prefix_metadata_boxes=4,neighbor_stream_boxes=sum(x['neighbor_stream_boxes'] for x in records),leaf_boxes=sum(x['leaf_boxes'] for x in records)+2,transformations=records,prefix_transformation=prefix,actual_projection_repair=actual_record,modules=modules,previous_candidate_preserved=str(OLD/'FLATTENED-SOURCE.json'),flattener_sha256=hashlib.sha256((HERE/'flatten_modules.py').read_bytes()).hexdigest())
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'modules','transformations'}}))
