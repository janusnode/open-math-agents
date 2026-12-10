"""Generate a resource candidate, not a checked proof. Originals remain immutable.
Adapted from Janus R10 H4 generate_rowgood_fallback.py and C3 split_metadata.py.
"""
from pathlib import Path
import importlib.util,json,re,hashlib
HERE=Path(__file__).resolve().parent;R10=HERE.parent;OUT=HERE/'rowgood';OUT.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('flat',R10/'stage-h2/flatten_modules.py');f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
prior=json.loads((HERE/'FLATTENED-SOURCE.json').read_text());order=[];changes=[]
for m in prior['modules']:
 p=Path(m['path']);s=p.read_text()
 assert hashlib.sha256(s.encode()).hexdigest()==m['source_sha256'],p
 if re.fullmatch(r'Seed1Data\d+',p.stem):
  n=int(re.search(r'^def next \(u v : Fin (\d+)\)',s,re.M)[1]);a=s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\ntheorem distance_zero');b=s.index('theorem oracle_facts',a)
  text=f'''def RowGood (u : Fin {n}) : Prop :=
  (∀ v : Fin {n}, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin {n}, distance u v≤{n}) ∧
  (∀ v : Fin {n}, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin {n}) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance
'''
  for u in range(n):
   text+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\ntheorem row_good{u:02d} : RowGood {u} := by decide\n'
  text+=f'theorem all_rows : ∀ u : Fin {n}, RowGood u := by\n  intro u\n  fin_cases u\n'+''.join(f'  · exact row_good{u:02d}\n' for u in range(n))
  text+=f'''theorem distance_zero (u v : Fin {n}) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin {n}) : distance u v≤{n} := (all_rows u).2.1 v
theorem local_step (u v : Fin {n}) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

'''
  t=s[:a]+text+s[b:];q=OUT/p.name;q.write_text(t);changes.append({'module':p.stem,'n':n,'added_bytes':len(t.encode())-len(s.encode())});order.append(q)
 else:order.append(p)
namespace='R10Seed1Certificate';body,records=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
credit='/-! Missing seed1 closure by janusnode. Based on the checked Janus round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nand Janus round6 matching theory. All finite data are checked in the Lean kernel. -/\n'
solution=namespace+'.R10Seed1.raw_seed1_closed'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H3 :=\n  '+solution+'\n'
native='import Mathlib\n\n'+credit+body+'\ntheorem Seed1StandaloneAudit : '+namespace+'.R10Seed1.RawH3 :=\n  '+solution+'\n#print axioms Seed1StandaloneAudit\n'
proof=OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H3.lean';proof.parent.mkdir(exist_ok=True);proof.write_text(site);(OUT/'Seed1RowGoodStandalone.lean').write_text(native)
(OUT/'compile_bounded.py').write_text((HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,HERE.parent/'build',"))
report=dict(status='Generated only; no standalone kernel pass yet',modules=records,changes=changes,site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),proof=str(proof))
(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k not in {'modules','changes'}}));print('added',sum(x['added_bytes'] for x in changes))
assert len(site.encode())<=524288
