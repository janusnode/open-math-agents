import TwentyTwoMatching
import TwentyTwoHover
/-!
# Uniqueness of six-edge extensions under symmetry on occurring five-edge paths

A six-edge path where the forward continuation branches must have a
unique predecessor, since the absence of a 32-cycle forbids branching
both ways. Transport the reverse five-edge prefix to the original one.
The image of the last edge must differ from the original last edge,
hence these exhaust the two possible next edges and both have equally
many completions. Transport and the forced predecessor then contradict
forward branching. Adapted from the analogous arguments at girth 20.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

def Penta (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2 ∧ g (a 3)=b 3 ∧ g (a 4)=b 4 ∧ g (a 5)=b 5

def Unique6 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a 4=b 4 → a 5=b 5 → a 6=b 6 → a=b

def Unique5 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a 4=b 4 → a 5=b 5 → a=b

def back (a : Ring V) : Ring V := fun i => a (6-i)

lemma Good.back (ga : Good G a) : Good G (TwentyTwo.back a) := by
  have e : TwentyTwo.back a=TwentyTwo.flip (TwentyTwo.atIndex a 6) := by
    funext i
    simp [TwentyTwo.back,TwentyTwo.flip,TwentyTwo.atIndex,sub_eq_neg_add]
  rw [e]
  exact (ga.atIndex 6).flip

variable [Fintype V]

noncomputable def six (G : SimpleGraph V) (a : Ring V) :=
  Finset.univ.filter fun b : Ring V =>
    Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=a 4 ∧ b 5=a 5 ∧ b 6=a 6

lemma mf : b ∈ six G a ↔
    Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=a 4 ∧ b 5=a 5 ∧ b 6=a 6 := by
  simp [six]

lemma six_le (g : G ≃g G)
    (h0 : g (b 0)=a 0) (h1 : g (b 1)=a 1) (h2 : g (b 2)=a 2)
    (h3 : g (b 3)=a 3) (h4 : g (b 4)=a 4) (h5 : g (b 5)=a 5) (h6 : g (b 6)=a 6) :
    (six G b).card ≤ (six G a).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨gc,e0,e1,e2,e3,e4,e5,e6⟩ := mf.mp hc
    exact mf.mpr ⟨gc.map g,by simp [e0,h0],by simp [e1,h1],by simp [e2,h2],
      by simp [e3,h3],by simp [e4,h4],by simp [e5,h5],by simp [e6,h6]⟩
  · intro s _ t _ e
    exact funext fun i => g.injective (congrFun e i)

lemma six_back (a : Ring V) : (six G (back a)).card ≤ (six G a).card := by
  apply card_le_card_of_injOn back
  · intro c hc
    obtain ⟨gc,e0,e1,e2,e3,e4,e5,e6⟩ := mf.mp hc
    exact mf.mpr ⟨gc.back,e6,e5,e4,e3,e2,e1,e0⟩
  · intro s _ t _ e
    exact funext fun i => by simpa [back] using congrFun e (6-i)

variable [DecidableRel G.Adj]

private theorem Penta.upper (T : Penta G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) (g : G ≃g G)
    (h0 : g (a 6)=a 0) (h1 : g (a 5)=a 1) (h2 : g (a 4)=a 2)
    (h3 : g (a 3)=a 3) (h4 : g (a 2)=a 4) (h5 : g (a 1)=a 5)
    (hne : g (a 0)≠a 6) (gc : Good G c) :
    (six G c).card ≤ (six G a).card := by
  obtain ⟨s,e0,e1,e2,e3,e4,e5⟩ := T c a gc ga
  have u : G.Adj (a 5) (g (a 0)) := h5 ▸ g.map_rel_iff.mpr (ga.step 0).symm
  have v : G.Adj (a 5) (s (c 6)) := e5 ▸ s.map_rel_iff.mpr (gc.step 5)
  rcases three hd (ga.step 4).symm u (ga.step 5) v
      (by rw [← h4];exact g.injective.ne (ga.inj.ne (by decide)))
      (ga.inj.ne (by decide)) hne with h|h|h
  · exact (s.injective.ne (gc.inj.ne (by decide : (6:Fin 22)≠4)) (h.trans e4.symm)).elim
  · have hh : (six G c).card ≤ (six G (back a)).card := by
      apply six_le (s.trans g.symm)
      · exact g.symm_apply_eq.mpr (e0.trans h0.symm)
      · exact g.symm_apply_eq.mpr (e1.trans h1.symm)
      · exact g.symm_apply_eq.mpr (e2.trans h2.symm)
      · exact g.symm_apply_eq.mpr (e3.trans h3.symm)
      · exact g.symm_apply_eq.mpr (e4.trans h4.symm)
      · exact g.symm_apply_eq.mpr (e5.trans h5.symm)
      · exact g.symm_apply_eq.mpr h
    exact hh.trans (six_back a)
  · exact six_le s e0 e1 e2 e3 e4 e5 h

theorem Penta.next (T : Penta G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (ga : Good G a) (gb : Good G b)
    (e0 : b 0=a 0) (e1 : b 1=a 1) (e2 : b 2=a 2)
    (e3 : b 3=a 3) (e4 : b 4=a 4) (e5 : b 5=a 5) (e6 : b 6=a 6) : b 7=a 7 := by
  by_contra hn
  have prev (c : Ring V) (hc : c ∈ six G a) : c 21=a 21 := by
    obtain ⟨gc,f0,f1,f2,f3,f4,f5,f6⟩ := mf.mp hc
    rcases gc.hover ga hg h32 f0 f1 f2 f3 f4 f5 f6 with f|f
    · have h := gc.hover gb hg h32 (f0.trans e0.symm) (f1.trans e1.symm)
        (f2.trans e2.symm) (f3.trans e3.symm) (f4.trans e4.symm) (f5.trans e5.symm) (f6.trans e6.symm)
      have hb := (gb.hover ga hg h32 e0 e1 e2 e3 e4 e5 e6).resolve_left hn
      exact (h.resolve_left (fun k => hn (k.symm.trans f))).trans hb
    · exact f
  obtain ⟨g,h0,h1,h2,h3,h4,h5⟩ := T (back a) a ga.back ga
  change g (a 6)=a 0 at h0
  change g (a 5)=a 1 at h1
  change g (a 4)=a 2 at h2
  change g (a 3)=a 3 at h3
  change g (a 2)=a 4 at h4
  change g (a 1)=a 5 at h5
  let d := g ∘ back a
  let f := g ∘ back b
  have gd : Good G d := ga.back.map g
  have gf : Good G f := gb.back.map g
  have d0 : d 0=a 0 := h0
  have d1 : d 1=a 1 := h1
  have d2 : d 2=a 2 := h2
  have d3 : d 3=a 3 := h3
  have d4 : d 4=a 4 := h4
  have d5 : d 5=a 5 := h5
  have f0 : f 0=a 0 := (congrArg g e6).trans h0
  have f1 : f 1=a 1 := (congrArg g e5).trans h1
  have f2 : f 2=a 2 := (congrArg g e4).trans h2
  have f3 : f 3=a 3 := (congrArg g e3).trans h3
  have f4 : f 4=a 4 := (congrArg g e2).trans h4
  have f5 : f 5=a 5 := (congrArg g e1).trans h5
  have f6 : f 6=d 6 := congrArg g e0
  have ne : f 21 ≠ d 21 := g.injective.ne hn
  have hne : d 6 ≠ a 6 := by
    intro he
    exact ne ((prev _ (mf.mpr ⟨gf,f0,f1,f2,f3,f4,f5,f6.trans he⟩)).trans
      (prev _ (mf.mpr ⟨gd,d0,d1,d2,d3,d4,d5,he⟩)).symm)
  let r := fun c : Ring V => atIndex c 21
  have sub : (six G a).image r ⊆ six G (r a) := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    have h := prev c hc
    obtain ⟨gc,u,v,w,y,y4,y5,_⟩ := mf.mp hc
    exact mf.mpr ⟨gc.atIndex 21,h,u,v,w,y,y4,y5⟩
  have inj : Injective r := by
    intro u v he
    funext i
    simpa [r,atIndex] using congrFun he (i-21)
  have bij : (six G a).image r = six G (r a) := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj]
    exact T.upper hd ga g h0 h1 h2 h3 h4 h5 hne (ga.atIndex 21))
  have impossible (c : Ring V) (gc : Good G c) (u : c 0=a 0) (v : c 1=a 1)
      (w : c 2=a 2) (y : c 3=a 3) (y4 : c 4=a 4) (y5 : c 5=a 5) (z : c 6=d 6) (e : c 21=a 21) : False := by
    have hm : r c ∈ six G (r a) := mf.mpr ⟨gc.atIndex 21,e,u,v,w,y,y4,y5⟩
    rw [← bij] at hm
    obtain ⟨t,ht,he⟩ := mem_image.mp hm
    have he4 := (mf.mp ht).2.2.2.2.2.2.2
    exact hne (z.symm.trans ((congrFun (inj he).symm 6).trans he4))
  have ae : G.Adj (a 0) (a 21) := (ga.step 21).symm
  have de : G.Adj (a 0) (d 21) := d0 ▸ (gd.step 21).symm
  have fe : G.Adj (a 0) (f 21) := f0 ▸ (gf.step 21).symm
  rcases three hd (show G.Adj (a 0) (a 1) from ga.step 0) de fe ae
      (by rw [← d1];exact gd.inj.ne (by decide))
      (by rw [← f1];exact gf.inj.ne (by decide)) ne.symm with h|h|h
  · exact ga.inj.ne (by decide : (21:Fin 22)≠1) h
  · exact impossible d gd d0 d1 d2 d3 d4 d5 rfl h.symm
  · exact impossible f gf f0 f1 f2 f3 f4 f5 f6 h.symm

theorem Penta.unique6 (T : Penta G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) : Unique6 G := by
  have aux (n : ℕ) (a b : Ring V) (ga : Good G a) (gb : Good G b)
      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2) (h3 : a 3=b 3)
      (h4 : a 4=b 4) (h5 : a 5=b 5) (h6 : a 6=b 6) : a ↑n=b ↑n := by
    induction n generalizing a b with
    | zero => exact h0
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih _ _ ga.shift gb.shift h1 h2 h3 h4 h5 h6 (T.next hd hg h32 gb ga h0 h1 h2 h3 h4 h5 h6)
  intro a b ga gb h0 h1 h2 h3 h4 h5 h6
  funext i
  simpa using aux i.val a b ga gb h0 h1 h2 h3 h4 h5 h6

end TwentyTwo
#print axioms TwentyTwo.Penta.unique6
