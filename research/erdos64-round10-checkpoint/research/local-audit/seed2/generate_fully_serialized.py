"""Serialize internal finite leaf proofs too; preserve all external row theorem types."""
from pathlib import Path
import hashlib,importlib.util,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OUT=HERE/'fully-serialized';OUT.mkdir(exist_ok=True);OLD=HERE/'serialized'
IDS=[2,11,12,13,14,15,22,23,24,25];records=[]
for index in IDS:
    original=OLD/f'Seed2RowData{index:02}.lean';source=original.read_text()
    pattern=r'^theorem (leaves\d+_checked) : (foldStates .*?) := by decide$'
    changed,count=re.subn(pattern,lambda m:f'def {m[1]} : PLift ({m[2]}) := ⟨by decide +kernel⟩',source,flags=re.M|re.S)
    assert count==2,(index,count)
    changed,projections=re.subn(r'exact (leaves\d+_checked)(?!\.down)',r'exact \1.down',changed);assert projections==2
    target=OUT/original.name;target.write_text(changed)
    records.append(dict(row=index,original_path=str(original),original_sha256=hashlib.sha256(source.encode()).hexdigest(),
        transformed_path=str(target),transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),
        leaf_boxes=count,additional_bytes=len(changed.encode())-len(source.encode())))
tool=REPO/'.oma/erdos64-round10/stage-h2/flatten_modules.py'
spec=importlib.util.spec_from_file_location('seed_flat',tool);f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
R9=REPO/'.oma/erdos64-round9';IMPL=HERE.parent/'implementation'
dirs=[OUT,HERE,IMPL,*dict.fromkeys((REPO/x['source']).parent for x in json.loads((R9/'NATIVE-DEPENDENCIES.json').read_text())['modules'])]
order=f.dependency_order('Seed2RawSolution',dirs);namespace='R10Seed2Certificate';body,modules=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit='/-! Seed2 missing-coverage closure by janusnode. Source: checked Janus round6 matching theory and round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nwith positive potential certificates and synchronous PLift proof definitions for closed checks. All finite leaf streams are checked in the Lean kernel. -/\n'
native='import Mathlib\n\n'+credit+body+'\n#print axioms '+namespace+'.StageH4.raw_solution\nset_option pp.all true in\n#check @'+namespace+'.StageH4.raw_solution\n'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H4 :=\n  '+namespace+'.StageH4.raw_solution\n'
proof=OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.lean';proof.parent.mkdir(exist_ok=True)
assert len(site.encode())<=524288,len(site.encode())
proof.write_text(site);(OUT/'Seed2FullySerializedStandalone.lean').write_text(native)
driver=(HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,HERE.parent/'build',")
(OUT/'compile_bounded.py').write_text(driver)
report=dict(status='Generated fully serialized candidate, pending native and official checks',proof_file=str(proof),
    site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),
    native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),
    previous_candidate_preserved=str(OLD/'FLATTENED-SOURCE.json'),metadata_boxes=326,neighbor_stream_boxes=30,
    internal_leaf_boxes=sum(r['leaf_boxes'] for r in records),transformations=records,modules=modules,
    site_body_sha256=hashlib.sha256(body.encode()).hexdigest(),
    flattener_sha256=hashlib.sha256(tool.read_bytes()).hexdigest())
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'modules','transformations'}}))
