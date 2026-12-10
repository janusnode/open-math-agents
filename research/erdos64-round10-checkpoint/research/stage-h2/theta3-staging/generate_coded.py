"""Generate checked graph bridges and mirror transport; no graph is assumed equal."""
from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path(__file__).resolve().parent
REPO=ROOT.parents[3]
OLD=REPO/'.oma/erdos64-round10/stage-h2/bridge-research/first-turn'
static=json.loads((OLD/'STATIC-STAGING-PROPOSAL.json').read_text())
enc=json.loads((OLD/'CODED-MODEL-FEASIBILITY.json').read_text())
codes=[(x['n'],x['code_hex']) for x in enc['models']]
base='['+','.join(f'({a},{b})' for a,b in enc['base_edges'])+']'
group=lambda xs:'['+','.join(f'({n},{c})' for n,c in xs)+']'
G1,G2=group(codes[:3]),group(codes[3:])
H1=static['Hs']['H1']['proposed_body'];H2=static['preferred_full_context_leaves']['H2']['proposed_body']
lets=H1[:H1.index('∀ (V : Type)')]
H3=lets+'∀ (V : Type) (G : SimpleGraph V),\n(∃ p ∈ '+G1+', (F p.1 p.2) ⊑ G) ↔ (∃ p ∈ '+G2+', (F p.1 p.2) ⊑ G)'
meta=json.loads((ROOT/'receipts/CANDIDATE.json').read_text());ns=meta['namespace'];parmod=meta['parent_module']
old=ROOT/'experiments/two-open-triples';old.mkdir(parents=True,exist_ok=True)
for p in [ROOT/'reductions'/(meta['child']+'.lean'),ROOT/'native/CandidateReduction.lean',ROOT/'receipts/CANDIDATE.json']:
    q=old/p.name
    if not q.exists():shutil.copyfile(p,q)
main='''theorem main : H1 → H2 → H3 → OMA.PARENT.H1 := by
  intro h1 h2 h3 V G _ _ hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral _htriple hnuniq hcov hthree h5
  classical
  by_contra hn
  rcases h1 V G hdeg hbip h4 h6 h8 h10 h16 hcov h5 hthree with h32 | ⟨p,hp,hcopy⟩
  · apply hn
    exact ⟨5,by decide,by simpa using h32⟩
  · have split : p∈FIRST ∨ p∈SECOND := by
      change p∈(FIRST++SECOND) at hp
      exact List.mem_append.mp hp
    rcases split with hp | hp
    · exact (h2 V G hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn p hp) hcopy
    · obtain ⟨q,hq,hqcopy⟩ := (h3 V G).mpr ⟨p,hp,hcopy⟩
      exact (h2 V G hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn q hq) hqcopy
'''.replace('PARENT',parmod).replace('FIRST',G1).replace('SECOND',G2)
body='/- Honest six-model first-turn normalization and explicit mirror transport. Only the original three no-copy cases remain open. Credit: @janusnode. -/\nnamespace '+ns+'\nopen SimpleGraph\n\ndef H1 : Prop :=\n'+H1+'\n\ndef H2 : Prop :=\n'+H2+'\n\ndef H3 : Prop :=\n'+H3+'\n\n'+main+'\nend '+ns+'\n'
red='import OMAReductions.'+parmod+'\n\n'+body
(ROOT/'reductions'/(meta['child']+'.lean')).write_text(red)
(ROOT/'native/CandidateReduction.lean').write_text('import ExactParentType\n\n'+body)
(ROOT/'native/CodedH3Goal.lean').write_text('import Mathlib\nnamespace ThetaThreeFirstTurnCoded\nopen SimpleGraph\ndef MirrorGoal : Prop :=\n'+H3+'\nend ThetaThreeFirstTurnCoded\n')
meta.update(status='Local mirror-transport candidate; checks still required',reduction_bytes=len(red.encode()),reduction_sha256=hashlib.sha256(red.encode()).hexdigest(),H_lengths={'H1':len(H1),'H2':len(H2),'H3':len(H3)},leaf_scope='Only H2 remains open, containing the original3 models with all retained global premises and NoGoal. CleanTheta3/triple omitted strengthen this leaf; main uses no model-implies-triple assumption.')
(ROOT/'receipts/CANDIDATE.json').write_text(json.dumps(meta,indent=2)+'\n')
s='import FirstTurnNormalization\nimport CodedH1Goal\nimport CodedH3Goal\nnamespace ThetaThreeFirstTurnCoded\nopen SimpleGraph Function OddContact\n'
s+='def baseEdges : List (ℕ × ℕ) := '+base+'\n'
s+='''def model (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈baseEdges ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
instance (n c : ℕ) : DecidableRel (model n c).Adj := by unfold model; infer_instance
'''
s+='def allCodes : List (ℕ × ℕ) := '+group(codes)+'\n'
s+='def originals : List (ℕ × ℕ) := '+G1+'\ndef mirrors : List (ℕ × ℕ) := '+G2+'\n'
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\n'
for i,(n,c) in enumerate(codes):
    p=f'∀ u v : Fin {n}, (model {n} {c}).Adj u v ↔ (natEdgeGraph {n} ThetaThreeFirstTurn.Targets.edges{i:02}).Adj u v'
    s+=opts+f'def adj{i:02}_box : PLift ({p}) := ⟨by decide +kernel⟩\n'
    s+=f'theorem graph{i:02} : model {n} {c}=natEdgeGraph {n} ThetaThreeFirstTurn.Targets.edges{i:02} := by\n  ext u v\n  exact adj{i:02}_box.down u v\n'
for n in sorted(set(n for n,c in codes)):
    perm=[i+8 if 4<=i<12 else i-8 if 12<=i<20 else i for i in range(n)]
    s+=f'def swap{n} : Fin {n} → Fin {n} := !['+','.join(map(str,perm))+']\n'
    s+=f'def perm{n} : Equiv.Perm (Fin {n}) where\n  toFun := swap{n}\n  invFun := swap{n}\n  left_inv := by decide +kernel\n  right_inv := by decide +kernel\n'
for i in range(3):
    n,c=codes[i];_,mirror=codes[i+3]
    p=f'∀ u v : Fin {n}, (model {n} {mirror}).Adj (swap{n} u) (swap{n} v) ↔ (model {n} {c}).Adj u v'
    s+=opts+f'def isoAdj{i}_box : PLift ({p}) := ⟨by decide +kernel⟩\n'
    s+=f'def iso{i} : model {n} {c} ≃g model {n} {mirror} where\n  toEquiv := perm{n}\n  map_rel_iff\' := by intro u v; exact isoAdj{i}_box.down u v\n'
s+='''theorem coded_normalization {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (h5 : ¬CleanThetaData G 5) (hthree : CleanThetaData G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ p∈allCodes, (model p.1 p.2) ⊑ G := by
  rcases ThetaThreeFirstTurn.first_turn_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree with hc | ⟨i,t,ht,hcopy⟩
  · exact Or.inl hc
  · have hm := List.mem_of_getElem? ht
    simp only [ThetaThreeFirstTurn.Targets.targets,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
'''
for i,(n,c) in enumerate(codes):s+=f'    · refine Or.inr ⟨({n},{c}),by decide,?_⟩\n      change (model {n} {c}) ⊑ G\n      rw [graph{i:02}]\n      exact hcopy\n'
s+='''theorem solution : Goal := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
  exact coded_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
theorem mirror_transport {V : Type*} {G : SimpleGraph V} :
    (∃ p∈originals, (model p.1 p.2) ⊑ G) ↔ (∃ p∈mirrors, (model p.1 p.2) ⊑ G) := by
  constructor
  · rintro ⟨p,hp,⟨f⟩⟩
    simp only [originals,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
'''
for i in range(3):
    n,c=codes[i+3];s+=f'    · exact ⟨({n},{c}),by decide,⟨f.comp iso{i}.symm.toCopy⟩⟩\n'
s+='''  · rintro ⟨p,hp,⟨f⟩⟩
    simp only [mirrors,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
'''
for i in range(3):
    n,c=codes[i];s+=f'    · exact ⟨({n},{c}),by decide,⟨f.comp iso{i}.toCopy⟩⟩\n'
s+='''theorem mirror_solution : MirrorGoal := by
  intro V G
  exact mirror_transport
#print axioms solution
#print axioms mirror_solution
end ThetaThreeFirstTurnCoded
'''
(ROOT/'native/CodedModels.lean').write_text(s)
print(json.dumps({'H_lengths':meta['H_lengths'],'reduction_bytes':meta['reduction_bytes'],'coded_models_bytes':len(s.encode())}))
