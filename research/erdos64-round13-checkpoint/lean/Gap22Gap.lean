import Gap22Line
/-!
# Opposite continuations across a full gap
If two matching edges delimit a nonmatching run, an automorphism can
hold that segment fixed and change the exits at both ends. In particular
a four-edge run is forbidden in the absence of a 32-cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r : ℕ}

structure Gap (M : V → V) (a : Ring V) (r : ℕ) : Prop where
  lo : 3 ≤ r
  first : Mark M a 0
  inside : ∀ i : ℕ, 1 ≤ i → i+1 < r → ¬ Mark M a (↑i)
  last : Mark M a (↑r-1)

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma turnMark (a : Ring V) (m i : Fin 22) :
    Mark M (flip (atIndex a m)) i ↔ Mark M a (m-i-1) := by
  simp only [Mark,flip,atIndex]
  rw [show -(i+1)+m=m-i-1 by abel,show -i+m=m-i by abel,sub_add_cancel]
  exact ⟨fun h => S.flip_match h,fun h => S.flip_match h⟩

lemma mirror (h : Gap M a r) : Gap M (flip (atIndex a ↑r)) r := by
  refine ⟨h.lo,?_,?_,?_⟩
  · rw [turnMark S,sub_zero]; exact h.last
  · intro i hi hi'
    rw [turnMark S,sub_sub,← Nat.cast_succ,show ((↑r:Fin 22)-↑i.succ) = ↑(r-i.succ:ℕ) by
      symm; apply eq_sub_iff_add_eq.mpr; rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : i.succ ≤ r)]]
    exact h.inside _ (by omega) (by omega)
  · rw [turnMark S,show (↑r:Fin 22)-(↑r-1)-1=0 by abel]
    exact h.first

lemma fix (ha : Good G a) (h : Gap M a r) :
    ∃ g : G ≃g G, g (a 0)=a 0 ∧ g (a ↑r)=a ↑r ∧ g (a 21)≠a 21 := by
  obtain ⟨g,e0,e1,en,e2⟩ := startM S ha ha h.first h.first true
  change a 2=g (a 2) at e2
  have hr := h.lo
  have go (i : ℕ) (hi : 1 ≤ i) (hu : i<r) :
      a ↑i=g (a ↑i) ∧ a (↑i+1)=g (a (↑i+1)) := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨e1,e2⟩
    | succ i hi ih =>
      obtain ⟨e,f⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact ⟨f,line S ha (ha.map g) _ e f (h.inside i hi hu) (match_map S g _).symm⟩
  have e := (go (r-1) (by omega) (by omega)).2
  rw [← Nat.cast_succ,show (r-1).succ=r by omega] at e
  exact ⟨g,e0.symm,e.symm,en.symm⟩

theorem full (ha : Good G a) (h : Gap M a r) :
    ∃ g : G ≃g G, Meet G a (g ∘ a) r := by
  obtain ⟨g,g0,gr,gl⟩ := fix S ha h
  obtain ⟨j,jr,j0,jh⟩ := fix S (ha.atIndex ↑r).flip (mirror S h)
  simp only [flip,atIndex,neg_zero,zero_add,neg_add_cancel] at jr j0 jh
  rw [show -(21:Fin 22)+(↑r:Fin 22)=↑r+1 by
    rw [show -(21:Fin 22)=1 by decide,add_comm]] at jh
  by_cases ht : g (a (↑r+1))=a (↑r+1)
  · by_cases hu : j (a 21)=a 21
    · refine ⟨j.trans g,ha,ha.map _,?_,?_,?_,?_⟩
      · change a 0=g (j (a 0)); rw [j0,g0]
      · change a ↑r=g (j (a ↑r)); rw [jr,gr]
      · change a 21≠g (j (a 21));rw [hu];exact gl.symm
      · change a (↑r+1)≠g (j (a (↑r+1)))
        exact fun e => jh (g.injective (e.symm.trans ht.symm))
    exact ⟨j,ha,ha.map j,j0.symm,jr.symm,Ne.symm hu,jh.symm⟩
  exact ⟨g,ha,ha.map g,g0.symm,gr.symm,gl.symm,Ne.symm ht⟩

lemma noSix (h : Meet G a b 6) : False := by
  rcases h.ga.hover h.gb S.hg S.h32 h.h0
    (h.common S.hg (by decide) 1 (by decide))
    (h.common S.hg (by decide) 2 (by decide))
    (h.common S.hg (by decide) 3 (by decide))
    (h.common S.hg (by decide) 4 (by decide))
    (h.common S.hg (by decide) 5 (by decide)) h.he with e|e
  · exact h.after e
  exact h.before e

theorem noFour (ha : Good G a) (h : Gap M a 6) : False := by
  obtain ⟨_,hub⟩ := full S ha h
  exact noSix S hub

end TwentyTwo.Ports.Run
