"""Four independent raw H definitions and a composition main; no site action."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent;OUT=HERE/'packaging-stage';OUT.mkdir(exist_ok=True)
parent='OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1';child=parent+'_H3_R1'
module='OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1'
name='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.lean'
ts=json.loads((HERE/'CatalogueTargets.json').read_text())
definition=(HERE.parent/'submission-preflight/missing-child-definition.txt').read_text().strip()
tail=' → cycleGraph 32 ⊑ G';assert definition.endswith(tail)
gamma=definition[:-len(tail)]+' →\n    (¬ cycleGraph 32 ⊑ G) →\n    '
es=lambda pairs:'['+','.join('('+str(u)+','+str(v)+')'for u,v in pairs)+']'
model=lambda t:'('+str(t['vertexCount'])+','+es(t['edges'])+')'
catalogue='(['+','.join(model(t)for t in ts)+'] : List (ℕ × List (ℕ × ℕ)))'
graph=lambda n,edges:'(SimpleGraph.fromRel (fun (u v : Fin '+str(n)+') => (u.val,v.val) ∈ '+edges+'))'
copies=[f'Nonempty ({graph(t["vertexCount"],es(t["edges"]))}.Copy G)'for t in ts[:3]]
def closed(suffix):return '(∀ model ∈ ('+catalogue+suffix+'), ¬ Nonempty ('+graph('model.1','model.2')+'.Copy G))'
hs=[gamma+'('+' ∨\n      '.join(copies)+')',gamma+closed('.drop 3')+' →\n    '+closed('.take 3'),gamma+closed('.drop 16')+' →\n    '+closed('.drop 3'),gamma+closed('.drop 16')]
out=['import '+module,'','/- Staged missing-coverage reduction. Credit: @janusnode.','Each H is independent and contains raw graph data. No routing or merge is claimed. -/','namespace '+child,'open SimpleGraph','']
for i,h in enumerate(hs,1):out+=['def H'+str(i)+' : Prop :=\n  '+h,'']
args='V G hdeg hvt hbip hn4 hn6 hn8 hn10 hn16 htriple hmissing hno32'
out+=['theorem main : H1 → H2 → H3 → H4 → '+parent+'.H3 := by','  intro h1 h2 h3 h4 V G _ _ hdeg hvt hbip hn4 hn6 hn8 hn10 hn16 htriple hmissing','  classical','  by_contra hno32','  have lastClosed := h4 '+args,'  have middleClosed := h3 '+args+' lastClosed','  have seedsClosed := h2 '+args+' middleClosed','  have seed := h1 '+args,'  rcases seed with h | h | h']
for t in ts[:3]:out+=['  · exact seedsClosed '+model(t)+' (by decide) h']
out+=['','#print axioms main','end '+child,''];source='\n'.join(out);path=OUT/name;path.write_text(source)
probe='import Mathlib\n\nnamespace '+parent+'\nopen SimpleGraph\ndef H3 : Prop :=\n  '+definition+'\nend '+parent+'\n\n'+'\n'.join(source.splitlines()[1:]);(OUT/'MissingStagedProbe.lean').write_text(probe)
receipt={'draft':name,'sourceBytes':len(source.encode()),'sourceSHA256':hashlib.sha256(path.read_bytes()).hexdigest(),'exactRawParentDefinitionSHA256':hashlib.sha256(definition.encode()).hexdigest(),'catalogueSHA256':hashlib.sha256((HERE/'CatalogueTargets.json').read_bytes()).hexdigest(),'status':'draft; probe uses exact raw parent H3; no official child routing performed'}
(OUT/'DRAFT-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');(HERE/'build/packaging-stage').mkdir(exist_ok=True);print(json.dumps(receipt))
