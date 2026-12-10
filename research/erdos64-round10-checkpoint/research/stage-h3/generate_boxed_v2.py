"""Safe synchronous PLift resource candidate; not certified by generation.
Exact Lean4.33.1 sources: PLift is Type-valued; defs elaborate synchronously;
decide +kernel checks a standard auxiliary theorem in the Lean kernel.
"""
from pathlib import Path
import hashlib,importlib.util,json,re
HERE=Path(__file__).resolve().parent;OUT=HERE/'boxed-v2';OUT.mkdir(exist_ok=True)
prior=json.loads((HERE/'rowgood/FLATTENED-SOURCE.json').read_text())
spec=importlib.util.spec_from_file_location('flat',HERE.parent/'stage-h2/flatten_modules.py');f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
order=[];changes=[]
for m in prior['modules']:
 p=Path(m['path']);s=p.read_text();assert hashlib.sha256(s.encode()).hexdigest()==m['source_sha256'],p
 if re.fullmatch(r'Seed1Data\d+',p.stem):
  def sub(x):
   name,u=x[1],x[2]
   return f'def b{int(u):02d} : PLift (RowGood {u}) := ⟨by decide +kernel⟩'
  t,count=re.subn(r'theorem (row_good\d+) : RowGood (\d+) := by decide',sub,s)
  assert count>0
  t=re.sub(r'exact row_good(\d+)',lambda x:'exact b'+x[1]+'.down',t)
  serial=[0]
  def serialize(x):
   name,typ=x[1],x[2];serial[0]+=1;box='_sync'+str(serial[0])
   return f'def {box} : PLift ({typ}) := ⟨by decide +kernel⟩\ntheorem {name} : {typ} := {box}.down'
  t=re.sub(r'^theorem (neighbors_valid|stream\d+_exact) : (.*?) := by decide\s*$',serialize,t,flags=re.M)
  def serial_leaf(x):
   return f'def l{x[2]} : PLift ({x[3]}) := ⟨by decide +kernel⟩\n'
  t=re.sub(r'^theorem (leaves(\d+)_checked) : (.*?) := by decide\n',serial_leaf,t,flags=re.M|re.S)
  t=re.sub(r'\bleaves(\d+)_checked\b',lambda x:'l'+x[1]+'.down',t)
  q=OUT/p.name;q.write_text(t);order.append(q);changes.append(dict(module=p.stem,boxes=count))
 elif p.stem=='Seed1Closure':
  order.append(HERE/'closure-v2/Seed1Closure.lean')
 else:order.append(p)
namespace='R10Seed1Certificate';body,records=f.flattened_body(order,namespace)
module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1';solution=namespace+'.R10Seed1.raw_seed1_closed'
credit='/-! Missing seed1 closure by janusnode. Based on the checked Janus round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nand Janus round6 matching theory. Numeric certificate facts are checked in the Lean kernel. -/\n'
site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H3 :=\n  '+solution+'\n'
native='import Mathlib\n\n'+credit+body+'\ntheorem Seed1StandaloneAudit : '+namespace+'.R10Seed1.RawH3 :=\n  '+solution+'\n#print axioms Seed1StandaloneAudit\n'
proof=OUT/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H3.lean';proof.parent.mkdir(exist_ok=True);proof.write_text(site);(OUT/'Seed1BoxedStandalone.lean').write_text(native)
(OUT/'compile_bounded.py').write_text((HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,HERE.parent/'build',"))
d=dict(status='Generated only; whole-file and official checks required',modules=records,changes=changes,site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),native_bytes=len(native.encode()),native_sha256=hashlib.sha256(native.encode()).hexdigest(),proof=str(proof));(OUT/'FLATTENED-SOURCE.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps({k:v for k,v in d.items() if k not in {'modules','changes'}}));print('boxes',sum(x['boxes'] for x in changes))
