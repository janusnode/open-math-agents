"""Produce exact-H4 inline candidates; this script does not certify them."""
from pathlib import Path
import hashlib,importlib.util,json
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
tool=REPO/'.oma/erdos64-round10/stage-h2/flatten_modules.py'
spec=importlib.util.spec_from_file_location('seed_flat',tool);f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
R9=REPO/'.oma/erdos64-round9';IMPL=HERE.parent/'implementation'
dirs=[HERE,IMPL,*dict.fromkeys((REPO/x['source']).parent for x in json.loads((R9/'NATIVE-DEPENDENCIES.json').read_text())['modules'])]
order=f.dependency_order('Seed2RawSolution',dirs);namespace='R10Seed2Certificate';body,records=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit='/-! Seed2 missing-coverage closure by janusnode. Source: checked Janus round6 matching theory and round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nwith new positive potential certificates. All finite leaf streams are checked in the Lean kernel. -/\n'
native='import Mathlib\n\n'+credit+body+'\n#print axioms '+namespace+'.StageH4.raw_solution\nset_option pp.all true in\n#check @'+namespace+'.StageH4.raw_solution\n'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H4 :=\n  '+namespace+'.StageH4.raw_solution\n'
proof=HERE/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.lean';proof.parent.mkdir(exist_ok=True)
assert len(site.encode())<=524288,len(site.encode())
proof.write_text(site);(HERE/'Seed2Standalone.lean').write_text(native)
report=dict(status='Generated candidate, pending native/official checks',proof_file=str(proof),site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),native_bytes=len(native.encode()),flattener_sha256=hashlib.sha256(tool.read_bytes()).hexdigest(),modules=records)
(HERE/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='modules'}))
