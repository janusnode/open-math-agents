import Corner22
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V}

def Aligned (G : SimpleGraph V) (a : Ring V) : Prop :=
  ∃ b c, Corner G a b c ∧ (b 3=a 3 ↔ c 3=a 19)

lemma Corner.aligned (j : Corner G a b c) : ∃ z, Good G z ∧ Aligned G z := by
  by_cases p : b 3=a 3 ↔ c 3=a 19
  · exact ⟨a,j.ga,b,c,j,p⟩
  by_cases q : c 19=b 19 ↔ a 3=b 3
  · exact ⟨_,j.rot.ga,_,_,j.rot,q⟩
  refine ⟨_,j.rot.rot.ga,_,_,j.rot.rot,?_⟩
  change a 19=c 3 ↔ b 19=c 19
  rw [show a 19=c 3 ↔ c 3=a 19 from eq_comm,show b 19=c 19 ↔ c 19=b 19 from eq_comm]
  rw [show a 3=b 3 ↔ b 3=a 3 from eq_comm] at q
  exact (show ∀ x y z : Prop, ¬(x ↔ y) → ¬(z ↔ x) → (y ↔ z) by intros;tauto) _ _ _ p q

lemma Aligned.map (h : Aligned G a) (g : G ≃g G) : Aligned G (g ∘ a) := by
  obtain ⟨b,c,j,e⟩ := h
  refine ⟨g ∘ b,g ∘ c,⟨j.ga.map g,
    ⟨j.rb.good.map g,congrArg g j.rb.e,congrArg g j.rb.e1,congrArg g j.rb.e2,g.injective.ne j.rb.ne⟩,
    ⟨j.lc.good.map g,congrArg g j.lc.e,congrArg g j.lc.e1,congrArg g j.lc.e2,g.injective.ne j.lc.ne⟩,
    congrArg g j.one,congrArg g j.two⟩,?_⟩
  simp only [comp_apply,g.injective.eq_iff]
  exact e

variable [Fintype V] [DecidableRel G.Adj]

lemma Calm.align (H : Calm G) (T : FourArc G) (ga : Good G a) : Aligned G a := by
  obtain ⟨b,c,j⟩ := T.corner H ga
  obtain ⟨z,gz,h⟩ := j.aligned
  obtain ⟨g,e⟩ := T.tetra.map H.u gz ga
  have eq : g ∘ z=a := funext e
  exact eq ▸ h.map g

private lemma iff_trans_iff (x y z : Prop) : ((x ↔ z) ↔ (y ↔ z)) ↔ (x ↔ y) := by
  by_cases p : z <;> simp [p]
  tauto

lemma Calm.angles (H : Calm G) (al : Aligned G a) (ga : Good G a)
    (rb : Leg G a b) (lc : Leg G (flip a) c) : b 20=c 20 ↔ (b 3=a 3 ↔ c 3=a 19) := by
  obtain ⟨d,f,j,e⟩ := al
  have a1 := rb.compare j.rb H ga
  have a2 : c 20=f 20 ↔ (c 3=a 19 ↔ f 3=a 19) := lc.compare j.lc H ga.flip
  have h : b 20=c 20 ↔ (b 20=d 20 ↔ c 20=f 20) := by
    constructor
    · intro h
      rw [h,j.two]
    intro eq
    by_cases p : b 20=d 20
    · exact p.trans (j.two.trans (eq.mp p).symm)
    have q : c 20≠d 20 := fun t => p (eq.mpr (t.trans j.two))
    have k : c 0=a 0 := lc.e
    have hb : b 21=d 21 := rb.one j.rb H ga
    have hc : c 21=d 21 := (j.rb.external lc H ga).symm
    apply third_eq H.hd (show G.Adj (d 21) (a 0) by rw [← j.rb.e];exact j.rb.good.step 21)
      (j.rb.good.step 20).symm _ _ _ _ p _ q
    · rw [← hb];exact (rb.good.step 20).symm
    · rw [← hc];exact (lc.good.step 20).symm
    · rw [← j.rb.e];exact j.rb.good.inj.ne (by decide)
    · rw [← rb.e];exact rb.good.inj.ne (by decide)
    · rw [← k];exact lc.good.inj.ne (by decide)
  rw [h,a1,a2,e]
  exact iff_trans_iff _ _ _

theorem Calm.touch (H : Calm G) (al : Aligned G a) (bl : Aligned G (flip b)) (ga : Good G a)
    (rb : Leg G a b) (lc : Leg G (flip a) c) (h : b 3≠a 3) (k : c 3≠a 19) :
    b 21=c 21 ∧ b 20=c 20 ∧ b 19≠c 19 := by
  have e := rb.external lc H ga
  have f := (H.angles al ga rb lc).mpr (iff_of_false h k)
  have j : Corner G a b c := ⟨ga,rb,lc,e,f⟩
  refine ⟨e,f,fun g => ?_⟩
  have w := (H.angles bl j.rot.ga j.rot.rb j.rot.lc).mp j.rot.two
  exact h (w.mp g.symm).symm

def LocalAligned (G : SimpleGraph V) (a : Ring V) : Prop :=
  Aligned G a ∧ (∀ b, Leg G a b → b 3≠a 3 → Aligned G (flip b))

def Corners (G : SimpleGraph V) (a : Ring V) : Prop :=
  ∀ i : Fin 22, i.val%2=0 → LocalAligned G (atIndex a (i+2))

lemma Calm.corners (H : Calm G) (T : FourArc G) (ga : Good G a) : Corners G a :=
  fun i _ => ⟨H.align T (ga.atIndex (i+2)),fun _ h _ => H.align T h.good.flip⟩

variable {B : Fin 22 → Ring V}

theorem Corona.touch (h : Corona G a B) (H : Calm G) (T : Corners G a) (i : Fin 22) (hi : i.val%2=0) :
    B i 1=B (i+2) 19 ∧ B i 2=B (i+2) 18 ∧ B i 3≠B (i+2) 17 := by
  have m := h.atPos i
  have l := h.atPos (i+2)
  have ga := h.base.atIndex (i+2)
  have rb : Leg G (atIndex a (i+2)) (atIndex (B (i+2)) 20) := by
    refine ⟨l.good.atIndex _,?_,?_,?_,?_⟩
    · simpa [atIndex] using l.l
    · simpa [atIndex,add_comm] using l.m
    · simpa [atIndex,add_comm] using l.r
    · simpa [atIndex,sub_eq_neg_add,show -(1:Fin 22)=21 by decide] using l.bot
  have lc : Leg G (flip (atIndex a (i+2))) (flip (B i)) := by
    refine ⟨m.good.flip,?_,?_,?_,?_⟩
    · simpa [atIndex,flip] using m.r
    · change B i 21=a (-1+(i+2))
      rw [m.m,show -(1:Fin 22)+(i+2)=i+1 by
        rw [show (2:Fin 22)=1+1 by decide];abel]
    · change B i 20=a (-2+(i+2))
      rw [m.l,show -(2:Fin 22)+(i+2)=i by abel]
    · change B i 1≠a (1+(i+2))
      rw [show (1:Fin 22)+(i+2)=i+3 by
        rw [show (3:Fin 22)=1+2 by decide];abel]
      exact m.top
  have x : atIndex (B (i+2)) 20 3≠atIndex a (i+2) 3 := by
    change B (i+2) 1≠a (3+(i+2))
    rw [add_comm 3]
    exact l.top
  have y : flip (B i) 3≠atIndex a (i+2) 19 := by
    change B i 19≠a (19+(i+2))
    rw [show (19:Fin 22)+(i+2)=i-1 by rw [add_comm 19,add_assoc,sub_eq_add_neg];rfl]
    exact m.bot
  obtain ⟨p,q,r⟩ := H.touch (T i hi).1 ((T i hi).2 _ rb x) ga rb lc x y
  exact ⟨p.symm,q.symm,r.symm⟩

end TwentyTwo
#print axioms TwentyTwo.Corona.touch
