import TwentyMatching
import TwentyHover
/-!
# Three-arc symmetry gives uniqueness on four edges

Assume all ordered three-edge paths occurring on 20-cycles are equivalent
under automorphisms. At a four-edge path, one end must have a unique
extension to prevent a 32-cycle. If the other end branches, transport
the reversed last three edges to the initial three. The transported
fourth edge and the original edge must differ. They exhaust the two
possible extensions, and both have the same cycle count. Consequently
every four-edge path on a face has this count. A forced predecessor
then gives a bijection onto its shifted family, contradicting branching.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

def Tri (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2 ∧ g (a 3)=b 3

def Unique4 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a 4=b 4 → a=b

def Unique3 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a=b

def back (a : Ring V) : Ring V := fun i => a (4-i)

lemma Good.back (ga : Good G a) : Good G (Twenty.back a) := by
  have e : Twenty.back a=Twenty.flip (Twenty.atIndex a 4) := by
    funext i
    simp [Twenty.back,Twenty.flip,Twenty.atIndex,sub_eq_neg_add]
  rw [e]
  exact (ga.atIndex 4).flip

variable [Fintype V]

noncomputable def four (G : SimpleGraph V) (a : Ring V) :=
  Finset.univ.filter fun b : Ring V =>
    Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=a 4

lemma mf : b ∈ four G a ↔
    Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=a 4 := by
  simp [four]

lemma four_le (g : G ≃g G)
    (h0 : g (b 0)=a 0) (h1 : g (b 1)=a 1) (h2 : g (b 2)=a 2)
    (h3 : g (b 3)=a 3) (h4 : g (b 4)=a 4) :
    (four G b).card ≤ (four G a).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨gc,e0,e1,e2,e3,e4⟩ := mf.mp hc
    exact mf.mpr ⟨gc.map g,by simp [e0,h0],by simp [e1,h1],by simp [e2,h2],
      by simp [e3,h3],by simp [e4,h4]⟩
  · intro s _ t _ e
    exact funext fun i => g.injective (congrFun e i)

lemma four_back (a : Ring V) : (four G (back a)).card ≤ (four G a).card := by
  apply card_le_card_of_injOn back
  · intro c hc
    obtain ⟨gc,e0,e1,e2,e3,e4⟩ := mf.mp hc
    exact mf.mpr ⟨gc.back,e4,e3,e2,e1,e0⟩
  · intro s _ t _ e
    exact funext fun i => by simpa [back] using congrFun e (4-i)

variable [DecidableRel G.Adj]

private theorem Tri.upper (T : Tri G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) (g : G ≃g G)
    (h0 : g (a 4)=a 0) (h1 : g (a 3)=a 1) (h2 : g (a 2)=a 2)
    (h3 : g (a 1)=a 3) (hne : g (a 0)≠a 4) (gc : Good G c) :
    (four G c).card ≤ (four G a).card := by
  obtain ⟨s,e0,e1,e2,e3⟩ := T c a gc ga
  have u : G.Adj (a 3) (g (a 0)) := h3 ▸ g.map_rel_iff.mpr (ga.step 0).symm
  have v : G.Adj (a 3) (s (c 4)) := e3 ▸ s.map_rel_iff.mpr (gc.step 3)
  rcases three hd (ga.step 2).symm u (ga.step 3) v
      (by rw [← h2];exact g.injective.ne (ga.inj.ne (by decide)))
      (ga.inj.ne (by decide)) hne with h|h|h
  · exact (s.injective.ne (gc.inj.ne (by decide : (4:Fin 20)≠2)) (h.trans e2.symm)).elim
  · have hh : (four G c).card ≤ (four G (back a)).card := by
      apply four_le (s.trans g.symm)
      · exact g.symm_apply_eq.mpr (e0.trans h0.symm)
      · exact g.symm_apply_eq.mpr (e1.trans h1.symm)
      · exact g.symm_apply_eq.mpr (e2.trans h2.symm)
      · exact g.symm_apply_eq.mpr (e3.trans h3.symm)
      · exact g.symm_apply_eq.mpr h
    exact hh.trans (four_back a)
  · exact four_le s e0 e1 e2 e3 h

theorem Tri.next (T : Tri G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (ga : Good G a) (gb : Good G b)
    (e0 : b 0=a 0) (e1 : b 1=a 1) (e2 : b 2=a 2)
    (e3 : b 3=a 3) (e4 : b 4=a 4) : b 5=a 5 := by
  by_contra hn
  have prev (c : Ring V) (hc : c ∈ four G a) : c 19=a 19 := by
    obtain ⟨gc,f0,f1,f2,f3,f4⟩ := mf.mp hc
    rcases gc.hover ga hg h32 f0 f1 f2 f3 f4 with f|f
    · have h := gc.hover gb hg h32 (f0.trans e0.symm) (f1.trans e1.symm)
        (f2.trans e2.symm) (f3.trans e3.symm) (f4.trans e4.symm)
      have hb := (gb.hover ga hg h32 e0 e1 e2 e3 e4).resolve_left hn
      exact (h.resolve_left (fun k => hn (k.symm.trans f))).trans hb
    · exact f
  obtain ⟨g,h0,h1,h2,h3⟩ := T (back a) a ga.back ga
  change g (a 4)=a 0 at h0
  change g (a 3)=a 1 at h1
  change g (a 2)=a 2 at h2
  change g (a 1)=a 3 at h3
  let d := g ∘ back a
  let f := g ∘ back b
  have gd : Good G d := ga.back.map g
  have gf : Good G f := gb.back.map g
  have d0 : d 0=a 0 := h0
  have d1 : d 1=a 1 := h1
  have d2 : d 2=a 2 := h2
  have d3 : d 3=a 3 := h3
  have f0 : f 0=a 0 := (congrArg g e4).trans h0
  have f1 : f 1=a 1 := (congrArg g e3).trans h1
  have f2 : f 2=a 2 := (congrArg g e2).trans h2
  have f3 : f 3=a 3 := (congrArg g e1).trans h3
  have f4 : f 4=d 4 := congrArg g e0
  have ne : f 19 ≠ d 19 := g.injective.ne hn
  have hne : d 4 ≠ a 4 := by
    intro he
    exact ne ((prev _ (mf.mpr ⟨gf,f0,f1,f2,f3,f4.trans he⟩)).trans
      (prev _ (mf.mpr ⟨gd,d0,d1,d2,d3,he⟩)).symm)
  let r := fun c : Ring V => atIndex c 19
  have sub : (four G a).image r ⊆ four G (r a) := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    have h := prev c hc
    obtain ⟨gc,u,v,w,y,_⟩ := mf.mp hc
    exact mf.mpr ⟨gc.atIndex 19,h,u,v,w,y⟩
  have inj : Injective r := by
    intro u v he
    funext i
    simpa [r,atIndex] using congrFun he (i-19)
  have bij : (four G a).image r = four G (r a) := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj]
    exact T.upper hd ga g h0 h1 h2 h3 hne (ga.atIndex 19))
  have impossible (c : Ring V) (gc : Good G c) (u : c 0=a 0) (v : c 1=a 1)
      (w : c 2=a 2) (y : c 3=a 3) (z : c 4=d 4) (e : c 19=a 19) : False := by
    have hm : r c ∈ four G (r a) := mf.mpr ⟨gc.atIndex 19,e,u,v,w,y⟩
    rw [← bij] at hm
    obtain ⟨t,ht,he⟩ := mem_image.mp hm
    have he4 := (mf.mp ht).2.2.2.2.2
    exact hne (z.symm.trans ((congrFun (inj he).symm 4).trans he4))
  have ae : G.Adj (a 0) (a 19) := (ga.step 19).symm
  have de : G.Adj (a 0) (d 19) := d0 ▸ (gd.step 19).symm
  have fe : G.Adj (a 0) (f 19) := f0 ▸ (gf.step 19).symm
  rcases three hd (show G.Adj (a 0) (a 1) from ga.step 0) de fe ae
      (by rw [← d1];exact gd.inj.ne (by decide))
      (by rw [← f1];exact gf.inj.ne (by decide)) ne.symm with h|h|h
  · exact ga.inj.ne (by decide : (19:Fin 20)≠1) h
  · exact impossible d gd d0 d1 d2 d3 rfl h.symm
  · exact impossible f gf f0 f1 f2 f3 f4 h.symm

theorem Tri.unique4 (T : Tri G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) : Unique4 G := by
  have aux (n : ℕ) (a b : Ring V) (ga : Good G a) (gb : Good G b)
      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2) (h3 : a 3=b 3)
      (h4 : a 4=b 4) : a ↑n=b ↑n := by
    induction n generalizing a b with
    | zero => exact h0
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih _ _ ga.shift gb.shift h1 h2 h3 h4 (T.next hd hg h32 gb ga h0 h1 h2 h3 h4)
  intro a b ga gb h0 h1 h2 h3 h4
  funext i
  simpa using aux i.val a b ga gb h0 h1 h2 h3 h4

end Twenty
#print axioms Twenty.Tri.unique4
