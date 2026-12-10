"""Serialize closed oracle proofs in PLift-valued definitions, without adding axioms.

The failed theorem-based candidate is immutable. The assembled all_rows proof
uses each box's down projection directly; no redundant proposition aliases.
"""
from pathlib import Path
import hashlib,importlib.util,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OUT=HERE/'boxed';OUT.mkdir(exist_ok=True);OLD=HERE/'rowgood'
IDS=[2,11,12,13,14,15,22,23,24,25];records=[]
for index in IDS:
    original=OLD/f'Seed2RowData{index:02}.lean';source=original.read_text()
    pattern=r'theorem row_good(\d+) : RowGood (\d+) := by decide'
    changed,count=re.subn(pattern,lambda m:f'def b{m[1]} : PLift (RowGood {m[2]}) := ⟨by decide +kernel⟩',source)
    n=int(re.search(r'^def next \(u v : Fin (\d+)\)',source,re.M)[1]);assert count==n
    changed,down_count=re.subn(r'exact row_good(\d+)',r'exact b\1.down',changed);assert down_count==n
    assert 'row_good' not in changed
    target=OUT/original.name;target.write_text(changed)
    records.append(dict(row=index,n=n,original_path=str(original),original_sha256=hashlib.sha256(source.encode()).hexdigest(),
        transformed_path=str(target),transformed_sha256=hashlib.sha256(changed.encode()).hexdigest(),boxes=count))
tool=REPO/'.oma/erdos64-round10/stage-h2/flatten_modules.py'
spec=importlib.util.spec_from_file_location('seed_flat',tool);f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
R9=REPO/'.oma/erdos64-round9';IMPL=HERE.parent/'implementation'
dirs=[OUT,HERE,IMPL,*dict.fromkeys((REPO/x['source']).parent for x in json.loads((R9/'NATIVE-DEPENDENCIES.json').read_text())['modules'])]
order=f.dependency_order('Seed2RawSolution',dirs);namespace='R10Seed2Certificate';body,modules=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit='/-! Seed2 missing-coverage closure by janusnode. Source: checked Janus round6 matching theory and round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nwith positive potential certificates and synchronous PLift proof definitions. All finite leaf streams are checked in the Lean kernel. -/\n'
native='import Mathlib\n\n'+credit+body+'\n#print axioms '+namespace+'.StageH4.raw_solution\nset_option pp.all true in\n#check @'+namespace+'.StageH4.raw_solution\n'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H4 :=\n  '+namespace+'.StageH4.raw_solution\n'
proof=OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.lean';proof.parent.mkdir(exist_ok=True)
assert len(site.encode())<=524288,len(site.encode())
proof.write_text(site);(OUT/'Seed2BoxedStandalone.lean').write_text(native)
driver=(HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,HERE.parent/'build',")
(OUT/'compile_bounded.py').write_text(driver)
report=dict(status='Generated boxed candidate, pending full native and official checks',proof_file=str(proof),
    site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),
    native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),
    original_candidate_preserved=str(HERE/'FLATTENED-SOURCE.json'),
    failed_rowgood_candidate_preserved=str(OLD/'FLATTENED-SOURCE.json'),
    boxed_facts=sum(r['boxes'] for r in records),transformations=records,modules=modules,
    site_body_sha256=hashlib.sha256(body.encode()).hexdigest(),
    flattener_sha256=hashlib.sha256(tool.read_bytes()).hexdigest())
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'modules','transformations'}}))
