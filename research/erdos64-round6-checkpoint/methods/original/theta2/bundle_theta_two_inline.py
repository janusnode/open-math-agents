"""Make one reduction-compatible theorem with all auxiliary data local."""
from pathlib import Path
import re,json,hashlib
here=Path(__file__).resolve().parent
old=here.parents[1]/'erdos64-round5/overlap'
public=(old/'ThetaPublic.lean').read_text()
dt=public[public.index('def reindex ('):public.index('private theorem align_edge {')]
dt+=public[public.index('def CleanTheta {'):public.index('/-- A repeated ordered two-edge path')]
nf=(old/'ThetaSixNoFourth.lean').read_text()
nf=nf[nf.index('private lemma step_adj'):nf.index('def interval (')]
mods=[('DodecagonTheta',dt,'DT_'),('ThetaSixNoFourth',nf,'NF_'),
      ('ThetaTwoCoverage',(here/'ThetaTwoCoverage.lean').read_text(),'TC_'),
      ('ThetaTwoCoverage',(here/'ThetaTwoFourSupports.lean').read_text(),'TC_')]
names={}
for ns,src,prefix in mods:
    decls=re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(?:def|lemma|theorem)\s+(\w+)',src,re.M)
    names.setdefault(ns,{}).update({name:prefix+name for name in decls})
parts=[]
for ns,src,prefix in mods:
    src='\n'.join(line for line in src.splitlines()
                  if not line.startswith(('import ','namespace ','open ','end '+ns,'#print ')))
    for other,decls in names.items():
        for name,new in sorted(decls.items(),key=lambda x:-len(x[0])):
            src=src.replace(other+'.'+name,new)
    for name,new in sorted(names[ns].items(),key=lambda x:-len(x[0])):
        src=re.sub(r'(?<![\w.])'+re.escape(name)+r'\b',new,src)
    src=re.sub(r'^@\[[^\n]*\]\s*','',src,flags=re.M)
    src=re.sub(r'^(?:private\s+)?(?:lemma|theorem)\s+','have ',src,flags=re.M)
    src=re.sub(r'^(?:private\s+)?(?:noncomputable\s+)?def\s+(\w*forward)\b','let rec \\1',src,flags=re.M)
    src=re.sub(r'^(?:private\s+)?(?:noncomputable\s+)?def\s+','let ',src,flags=re.M)
    src=src.replace('Type*','Type').replace('/--','/-').replace('/-!','/-')
    if ns=='ThetaSixNoFourth':
        src=src.replace('by simpa using hf','by simpa [NF_forward_length] using hf').replace('by simpa using hr','by simpa [NF_forward_length] using hr')
        start=src.index('let rec NF_forward')
        end=src.index('\n\nhave NF_forward_length',start)
        src=src[:start]+'''let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
  Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
    (Walk.nil.copy rfl (by simp))
    (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
      (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))'''+src[end:]
    src=re.sub(r'(let TC_copyEquiv[^\n]*\n[^\n]*) where\n(.*?right_inv[^\n]*)',r'\1 := {\n\2\n}',src,flags=re.S)
    parts.append('\n'.join('  '+line if line else '' for line in src.splitlines()))
head='''import Mathlib

namespace ThetaTwoInline
open SimpleGraph Function
open Fin.NatCast

/- Theta2 rich data, with every auxiliary definition local to this proof. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma theta_two_rich_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y) ∧
    (∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D) := by
  classical
'''
end='''
  have girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)
  exact ⟨TC_all_two_paths_of_clean_theta_two G hdeg hvt girth htheta,
    TC_four_supports_of_clean_theta_two G hdeg hvt girth htheta⟩

#print axioms theta_two_rich_data
end ThetaTwoInline
'''
out=here/'ThetaTwoInline.lean'
out.write_text(head+'\n'.join(parts)+end)
print(json.dumps({'source':str(out),'lines':len(out.read_text().splitlines()),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
