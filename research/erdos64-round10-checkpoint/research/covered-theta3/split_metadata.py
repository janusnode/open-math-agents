"""Split only closed positive-path metadata facts; no checker is weakened."""
from pathlib import Path
import json,sys
H=Path(__file__).resolve().parent
GROUP=8
def split(i):
 ns=f'C3Meta{i:02d}';source=H/f'{ns}.lean';s=source.read_text();n=json.loads((H/f'C3Row{i:02d}-data.json').read_text())['N']
 saved=H/'metadata-monolithic-unchecked';saved.mkdir(exist_ok=True)
 original=saved/f'{ns}.lean.unchecked'
 if original.exists():s=original.read_text()
 else:original.write_text(s)
 a=s.index('namespace '+ns);b=s.index('set_option maxRecDepth',a);c=s.index('theorem oracle_facts',b);d=s.index('def center',c)
 data=s[a:b]+f'def RowGood (u : Fin {n}) : Prop :=\n  (∀ v : Fin {n}, distance u v=0 ↔ u=v) ∧\n  (∀ v : Fin {n}, distance u v≤{n}) ∧\n  (∀ v : Fin {n}, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)\n'
 data+=f'instance (u : Fin {n}) : Decidable (RowGood u) := by\n  unfold RowGood\n  infer_instance\nend {ns}\n'
 (H/f'C3OracleData{i:02d}.lean').write_text('import C3Targets\nimport PackedTraceSoundness\n'+data)
 groups=[]
 for start in range(0,n,GROUP):
  k=start//GROUP;mod=f'C3Oracle{i:02d}G{k:02d}';groups.append(mod);t=f'import C3OracleData{i:02d}\nnamespace {ns}\nopen SimpleGraph OddContact\n'
  for u in range(start,min(n,start+GROUP)):
   t+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\n'+f'theorem row_good{u:02d} : RowGood {u} := by decide\n'
   t+=f'#print axioms row_good{u:02d}\n'
  t+='end '+ns+'\n';(H/f'{mod}.lean').write_text(t)
 t='\n'.join('import '+x for x in groups)+'\nnamespace '+ns+'\nopen SimpleGraph OddContact\n'
 t+=f'theorem all_rows : ∀ u : Fin {n}, RowGood u := by\n  intro u\n  fin_cases u\n'+''.join(f'  · exact row_good{u:02d}\n' for u in range(n))
 t+=f'theorem distance_zero (u v : Fin {n}) : distance u v=0 ↔ u=v := (all_rows u).1 v\n'
 t+=f'theorem distance_bound (u v : Fin {n}) : distance u v≤{n} := (all_rows u).2.1 v\n'
 t+=f'theorem local_step (u v : Fin {n}) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h\n'
 t+=s[c:d]+'#print axioms oracle_valid\n#print axioms lengths_valid\nend '+ns+'\n';(H/f'C3OracleFacts{i:02d}.lean').write_text(t)
 wrapper=f'import C3OracleFacts{i:02d}\nnamespace {ns}\nopen SimpleGraph Function OddContact Fin.NatCast\n'+s[d:]
 source.write_text(wrapper)
 print(json.dumps(dict(row=i,N=n,batchCount=len(groups),batchSize=GROUP,split=True)))
if __name__=='__main__':
 for a in sys.argv[1:] or ['5']:split(int(a))
