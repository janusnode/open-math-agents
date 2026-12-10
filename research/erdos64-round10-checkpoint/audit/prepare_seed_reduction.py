"""Replace the unsubmitted overlong catalogue split by three concrete seed cases."""
from pathlib import Path
import hashlib,json,re,shutil,subprocess
R=Path(__file__).resolve().parent;REPO=R.parents[1];D=R/'staged-submission'
name='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1'
p=D/'reductions'/(name+'.lean');old=p.read_text()
archive=R/'experiments/overlong-catalogue-reduction';archive.mkdir(parents=True,exist_ok=True)
saved=archive/p.name
if not saved.exists():shutil.copyfile(p,saved)
h1=re.search(r'def H1 : Prop :=\n(.*?)\n\ndef H2',old,re.S).group(1)
ctx=h1.split('    (Nonempty',1)[0]
catalog=json.loads((REPO/'.oma/erdos64-round9/theta5-missing/CatalogueTargets.json').read_text())
ns='OMA.R_'+name.replace('.','_');target='OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3'
parts=['import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1\n\n/- Three independent finite seed exclusions and the checked normalization. Credit: @janusnode. -/\nnamespace '+ns+'\nopen SimpleGraph\n\ndef H1 : Prop :=\n'+h1+'\n']
for k,t in enumerate(catalog[:3],2):
    es='['+','.join('('+str(a)+','+str(b)+')' for a,b in t['edges'])+']'
    graph='(SimpleGraph.fromRel (fun (u v : Fin '+str(t['vertexCount'])+') => (u.val,v.val) ∈ '+es+'))'
    parts.append('\ndef H'+str(k)+' : Prop :=\n'+ctx+'    ¬ Nonempty ('+graph+'.Copy G)\n')
args='V G hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32'
parts.append('\ntheorem main : H1 → H2 → H3 → H4 → '+target+' := by\n  intro hn hA hB hC V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing\n  classical\n  by_contra hno32\n  rcases hn '+args+' with h | h | h\n  · exact hA '+args+' h\n  · exact hB '+args+' h\n  · exact hC '+args+' h\n\nend '+ns+'\n')
p.write_text(''.join(parts))
result=subprocess.run(['python3','tools/lint.py','reductions/'+p.name,'data/catalog.json'],cwd=D,text=True,capture_output=True)
data=json.loads(result.stdout);(D/'receipts/SEED-REDUCTION-LINT.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(dict(file=p.name,bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),H_lengths=[len(x) for x in data.get('hypotheses',[])],ok=data.get('ok'),errors=data.get('errors'))))
raise SystemExit(result.returncode)
