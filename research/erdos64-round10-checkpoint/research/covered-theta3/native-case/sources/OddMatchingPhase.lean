import OddContactIntervals
/-!
Necessary matching-phase filters for actual odd C12 overlap patterns.
The first new-cycle contact is on a forward matching edge. An old face phase
mu denotes that its forward matching edges start at indices congruent to mu.
-/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

/-- A matching phase at index0 propagates around the entire C12. -/
theorem mate_forward_phase {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hzero : mate hm (A 0)=A 1 ↔ mu.val=0) :
    ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val := by
  have hnat : ∀ n (hn : n<12),
      mate hm (A ⟨n,hn⟩)=A (⟨n,hn⟩+1) ↔ n%2=mu.val := by
    intro n
    induction n with
    | zero =>
      intro hn
      constructor
      · intro h
        exact (hzero.mp h).symm
      · intro h
        exact hzero.mpr h.symm
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hadd : (⟨n,by omega⟩ : Fin 12)+1=⟨n+1,hn⟩ := by
        apply Fin.ext
        change (n+1)%12=n+1
        exact Nat.mod_eq_of_lt hn
      have hstep := mate_forward_iff hm hvt hmin A (⟨n,by omega⟩ : Fin 12)
      rw [hadd] at hprev hstep
      have htoggle : (n+1)%2=mu.val ↔ ¬n%2=mu.val := by
        have := mu.isLt
        have := Nat.mod_lt n (by decide : 0<2)
        omega
      exact hstep.trans ((not_congr hprev).trans htoggle.symm)
  intro i
  exact hnat i.val i.isLt

def patternMatePhase (mu : Fin 2) : OverlapPattern → Bool
  | none => true
  | some (t,s,flip,_) =>
      decide (t.val%2=0 ∧
        (if flip then (s-1).val%2=mu.val else s.val%2=mu.val))

/-- The phase filter is necessary for every actual exact overlap. No scalar
prune, theta exclusion, or restriction to a selected finite graph is assumed. -/
theorem patternMatePhase_required {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (E A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hE : mate hm (E 0)=E 1)
    (hA : ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val)
    (p : OverlapPattern) (hp : ∀ i j, E i=A j ↔ OverlapRel p i j) :
    patternMatePhase mu p=true := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    have hstart : E t=A s := (hp t s).mpr (by
      change (t-t).val≤overlapLength k ∧ s=DodecagonTheta.reindex s flip (t-t)
      simp [DodecagonTheta.reindex])
    have hnext : E (t+1)=A (DodecagonTheta.reindex s flip 1) := (hp (t+1) _).mpr (by
      have hh : t+1-t=1 := by abel
      change (t+1-t).val≤overlapLength k ∧
        DodecagonTheta.reindex s flip 1=DodecagonTheta.reindex s flip (t+1-t)
      rw [hh]
      exact ⟨(by decide : ∀ k : Fin 3, 1≤overlapLength k) k,rfl⟩)
    have hpred : E (t+11) ∉ Set.range A := by
      rintro ⟨j,hj⟩
      have hi := (hp (t+11) j).mp hj.symm
      change (t+11-t).val≤overlapLength k ∧ _ at hi
      have hh : t+11-t=11 := by abel
      rw [hh] at hi
      have hk := (by decide : ∀ k : Fin 3, overlapLength k≤5) k
      have : 11≤overlapLength k := hi.1
      omega
    have hfirstMate : mate hm (E t)=E (t+1) := by
      rcases mate_on_cycle hm hmin E t with h | h
      · exact h
      · have hmem := mate_mem hm A (show E t∈Set.range A from ⟨s,hstart.symm⟩)
        rw [h] at hmem
        exact False.elim (hpred hmem)
    have hphaseE := mate_forward_phase hm hvt hmin E (0 : Fin 2)
      (show mate hm (E 0)=E 1 ↔ (0 : Fin 2).val=0 from ⟨fun _ => rfl,fun _ => hE⟩)
    have ht : t.val%2=0 := (hphaseE t).mp hfirstMate
    have hmateA : mate hm (A s)=A (DodecagonTheta.reindex s flip 1) := by
      rw [←hstart]
      exact hfirstMate.trans hnext
    cases flip
    · change decide (t.val%2=0 ∧ s.val%2=mu.val)=true
      apply decide_eq_true
      refine ⟨ht,(hA s).mp ?_⟩
      simpa only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte] using hmateA
    · have hnot : ¬mate hm (A s)=A (s+1) := by
        intro hforward
        have heq := A.injective (hforward.symm.trans hmateA)
        have hbad : ∀ s : Fin 12, s+1≠s-1 := by decide
        exact hbad s heq
      have hne : s.val%2≠mu.val := (not_congr (hA s)).mp hnot
      have hs := (by decide : ∀ s : Fin 12, ∀ mu : Fin 2,
        s.val%2≠mu.val → (s-1).val%2=mu.val) s mu hne
      change decide (t.val%2=0 ∧ (s-1).val%2=mu.val)=true
      exact decide_eq_true ⟨ht,hs⟩

#print axioms mate_forward_phase
#print axioms patternMatePhase_required
end OddContact
