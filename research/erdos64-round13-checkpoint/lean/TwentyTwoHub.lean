import TwentyTwoDetour
import Any22Trace
/-!
# Common intervals and parallel simple paths

The ends determine every common arc of length at most ten. At the
first unmatched vertex on each side, the girth separates the two faces.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {r : ℕ}

structure Hub (G : SimpleGraph V) (a b : Ring V) (r : ℕ) : Prop where
  ga : Good G a
  gb : Good G b
  h0 : a 0=b 0
  he : a ↑r=b ↑r
  before : a 21≠b 21
  after : a (↑r+1)≠b (↑r+1)

lemma Hub.symm (h : Hub G a b r) : Hub G b a r :=
  ⟨h.gb,h.ga,h.h0.symm,h.he.symm,h.before.symm,h.after.symm⟩

lemma Hub.common (h : Hub G a b r) (hg : Girth G) (hr : r ≤ 10)
    (i : ℕ) (hi : i ≤ r) : a ↑i=b ↑i := by
  induction i with
  | zero => exact h.h0
  | succ i ih =>
    have he : atIndex a ↑i 0=atIndex b ↑i 0 := by simpa [atIndex] using ih (by omega)
    by_contra hn
    have hd : atIndex a ↑i 1≠atIndex b ↑i 1 := by simpa [atIndex,add_comm] using hn
    let k : Fin 22 := ↑(r-i:ℕ)
    have hk : k.val=r-i := by
      change (↑(r-i:ℕ):Fin 22).val=r-i
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hne : k≠0 := by omega
    apply (h.ga.atIndex ↑i).apart (h.gb.atIndex ↑i) hg he hd k k hne hne (by omega)
    simpa [atIndex,k,← Nat.cast_add,Nat.sub_add_cancel (by omega : i ≤ r)] using h.he

lemma Hub.only (h : Hub G a b r) (hg : Girth G) (hr : 0<r) (hr' : r ≤ 10)
    {i j : Fin 22} (e : a i=b j) : i.val ≤ r := by
  by_contra! hi
  have hj : r<j.val := by
    by_contra! hj
    have f : a j=b j := by simpa using h.common hg hr' j.val hj
    exact hi.not_ge ((h.ga.inj (e.trans f.symm)).symm ▸ hj)
  by_cases hh : 22 < i.val+j.val
  · obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i j : Fin 22, 22 < i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 22) i j hh
    exact h.ga.flip.apart h.gb.flip hg h.h0 h.before _ _ h1 h2 h3 (by simpa [flip] using e)
  · have hv : (↑r : Fin 22).val=r := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have ei : (i-↑r).val=i.val-r := by rw [Fin.sub_val_of_le (by omega),hv]
    have ej : (j-↑r).val=j.val-r := by rw [Fin.sub_val_of_le (by omega),hv]
    apply (h.ga.atIndex ↑r).apart (h.gb.atIndex ↑r) hg
      (by simpa [atIndex] using h.he) (by simpa [atIndex,add_comm] using h.after)
      (i-↑r) (j-↑r) (by omega) (by omega) (by omega)
    simpa [atIndex] using e

def wing (c : Ring V) : Ring V := flip (atIndex c 21)

lemma Good.wing (h : Good G a) : Good G (TwentyTwo.wing a) := (h.atIndex 21).flip

lemma wing_eq (a : Ring V) (i : Fin 22) : wing a i = a (21-i) := by
  simp [wing,atIndex,flip,sub_eq_neg_add]

namespace Any
lemma Route.parallel (P Q : Route G) (h0 : P.v 0=Q.v 0) (he : P.last=Q.last)
    (p : ¬ P.sees P.last) (q : ¬ Q.sees Q.last)
    (h : ∀ x, P.sees x → Q.sees x → x=P.v 0)
    (hn : 3 ≤ P.n+Q.n) : cycleGraph (P.n+Q.n) ⊑ G := by
  have inj (i j : ℕ) (hi : i ≤ Q.n) (hj : j ≤ Q.n) (e : Q.v i=Q.v j) : i=j := by
    rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
    · rfl
    · exact (q ⟨j,hj,e.symm⟩).elim
    · exact (q ⟨i,hi,e⟩).elim
    · exact Q.inj i j hi hj e
  let R : Route G := {
    n := Q.n
    pos := Q.pos
    v := fun i => Q.v (Q.n-i)
    step := by
      intro i hi
      rw [show Q.n-i=Q.n-(i+1)+1 by omega]
      exact (Q.step _ (by omega)).symm
    inj := by
      intro i j hi hj e
      have := inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
      omega
  }
  have sep (x : V) (hx : P.sees x) (h' : R.sees x) : False := by
    obtain ⟨i,hi,rfl⟩ := h'
    change i<Q.n at hi
    change P.sees (Q.v (Q.n-i)) at hx
    by_cases hz : i=0
    · subst i
      exact p (he.symm ▸ hx)
    have eq := (h _ hx ⟨Q.n-i,by omega,rfl⟩).trans h0
    have := inj _ _ (by omega) (by omega) eq
    omega
  have hlast : R.last=Q.v 0 := by simp [R,Route.last]
  obtain ⟨T,hT,hT0,_,hTe,_⟩ := two_routes P R he sep
  change T.n=P.n+Q.n at hT
  rw [← hT]
  exact T.cycle (hTe.trans (hlast.trans (h0.symm.trans hT0.symm))) (by omega)

end Any
end TwentyTwo
#print axioms TwentyTwo.Any.Route.parallel
