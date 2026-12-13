import TwentyArm
/-!
# A two-edge gap on one side of the four-face perimeter

Shifting the starting point back one step reduces the second arm to
the one-edge construction. The extra step is disjoint from its tail.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
open Any
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

def wing2 (c : Ring V) : Ring V := flip (atIndex c 18)
lemma Good.wing2 (h : Good G a) : Good G (Twenty.wing2 a) := (h.atIndex 18).flip
lemma wing2_eq (a : Ring V) (i : Fin 20) : wing2 a i = a (18-i) := by
  simp [wing2,atIndex,flip,sub_eq_neg_add]

lemma arm2 (hg : Girth G) (gb : Good G b) (h : Hub G (wing2 b) a y)
    (hx : 0<x) (hx' : x ≤ 8) (hy : 0<y) (hy' : y ≤ 9) :
    ∃ P : Route G, P.n=40-x-2*y ∧ P.v 0=b 0 ∧ P.last=b ↑x ∧ ¬P.sees P.last ∧
      ∀ t, P.sees t → (t=b 0 ∨ ∃ i : Fin 20, x < i.val ∧ b i=t) ∨ t ∈ Set.range a := by
  have e : wing (atIndex b 19) = wing2 b := by
    funext i
    simp only [wing,wing2,flip,atIndex,add_assoc]
    rfl
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm hg (gb.atIndex 19) (e.symm ▸ h)
    (show 0<x+1 by omega) (by omega) hy hy'
  have start : Q.v 0=b 19 := hQ0
  have dest : Q.last=b ↑x := by
    rw [hQe,atIndex,Nat.cast_succ,add_assoc]
    exact congrArg b (by change (x:Fin 20)+0=↑x;rw [add_zero])
  have side (v : V) (hv : Q.sees v) :
      (∃ i : Fin 20, x < i.val ∧ b i=v) ∨ v ∈ Set.range a := by
    rcases q v hv with (f|⟨j,hj,f⟩)|f
    · exact .inl ⟨19,by change x<19;omega,f.symm⟩
    · exact .inl ⟨j+19,by rw [Fin.val_add];change x<(j.val+19)%20;omega,f⟩
    exact .inr f
  have no : ¬ Q.sees (b 0) := by
    intro seen
    rcases side _ seen with ⟨i,hi,eq⟩|⟨j,eq⟩
    · have := gb.inj eq
      omega
    · have l := h.only hg hy hy' (show wing2 b 18=a j from eq.symm)
      change 18 ≤ y at l
      omega
  let U : Route G := {
    n := 1
    v := fun i => if i=0 then b 0 else b 19
    pos := le_rfl
    step := by
      intro i hi
      rw [show i=0 by omega]
      exact (gb.step 19).symm
    inj := by intro i j hi hj _;omega
  }
  have us (v : V) (hv : U.sees v) : v=b 0 := by
    obtain ⟨i,hi,rfl⟩ := hv
    change i<1 at hi
    rw [show i=0 by omega]
    rfl
  obtain ⟨P,hP,hP0,_,hPe,p⟩ := two_routes U Q (show U.last=Q.v 0 from start.symm)
    (by intro v hv;rw [us v hv];exact no)
  have endP := hPe.trans dest
  refine ⟨P,by rw [hP];change 1+Q.n=40-x-2*y;omega,hP0,endP,?_,?_⟩
  · intro hv
    rcases (p _).mp hv with u|u
    · have eq := gb.inj (endP.symm.trans (us _ u))
      have iv := congrArg Fin.val eq
      rw [Fin.val_natCast,Fin.val_zero] at iv
      omega
    · exact hQ' (hPe ▸ u)
  · intro v hv
    rcases (p _).mp hv with u|u
    · exact .inl (.inl (us _ u))
    rcases side _ u with w|w
    · exact .inl (.inr w)
    exact .inr w

theorem chain64two (hg : Girth G) (mid : Hub G b c x)
    (left : Hub G (wing b) a y) (right : Hub G (wing2 c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8)
    (ac : Disjoint (Set.range a) (Set.range c))
    (bd : Disjoint (Set.range b) (Set.range d))
    (ad : Disjoint (Set.range a) (Set.range d)) : cycleGraph 64 ⊑ G := by
  obtain ⟨P,hP,hP0,hPe,hP',p⟩ := arm hg mid.ga left hx (by omega) hy (by omega)
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm2 hg mid.gb right hx (by omega) hz (by omega)
  rw [show 64=P.n+Q.n by omega]
  apply P.parallel Q (hP0.trans (mid.h0.trans hQ0.symm))
    (hPe.trans (mid.he.trans hQe.symm)) hP' hQ' _ (by omega)
  intro v hv hv'
  rw [hP0]
  rcases p v hv with (u|⟨i,hi,ei⟩)|u
  · exact u
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (hi.not_ge (mid.only hg hx (by omega) (ei.trans ej.symm))).elim
    · exact (Set.disjoint_left.mp bd ⟨i,ei⟩ w).elim
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (Set.disjoint_left.mp ac u ⟨j,ej⟩).elim
    · exact (Set.disjoint_left.mp ad u w).elim

end Twenty
#print axioms Twenty.chain64two
