import OddMatchingPhase
import OddSupportChoice
/-! Actual matching edges and complete face phases from literal old-face
branch data. Finite nonmembership is reflected through the injective copy;
no absence of an ambient edge or unrecorded cycle is inferred. -/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence

theorem mate_forward_of_faces {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A B : (cycleGraph 12).Copy H)
    (hstart : A 0∈Set.range B) (hback : A 11∉Set.range B) :
    mate hm (f (A 0))=f (A 1) := by
  rcases mate_on_cycle hm hmin (f.comp A) 0 with h | h
  · exact h
  · have hmem := mate_mem hm (f.comp B) ((mem_comp_range_iff f B (A 0)).mpr hstart)
    change mate hm (f (A 0))∈Set.range (f.comp B) at hmem
    have hb : mate hm (f (A 0))=f (A 11) := h
    rw [hb] at hmem
    exact False.elim (hback ((mem_comp_range_iff f B (A 11)).mp hmem))

/-- A single actual forward matching edge fixes a C12's complete parity phase. -/
theorem mate_phase_of_forward_at {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) (i : Fin 12) (mu : Fin 2)
    (hi : i.val%2=mu.val) (hmatch : mate hm (A i)=A (i+1)) :
    ∀ j : Fin 12, mate hm (A j)=A (j+1) ↔ j.val%2=mu.val := by
  classical
  let nu : Fin 2 := if mate hm (A 0)=A 1 then 0 else 1
  have hzero : mate hm (A 0)=A 1 ↔ nu.val=0 := by
    by_cases h : mate hm (A 0)=A 1 <;> simp [nu,h]
  have hphase := mate_forward_phase hm hvt hmin A nu hzero
  have hiNu : i.val%2=nu.val := (hphase i).mp hmatch
  have heq : nu=mu := Fin.ext (hiNu.symm.trans hi)
  rw [heq] at hphase
  exact hphase

#print axioms mate_forward_of_faces
#print axioms mate_phase_of_forward_at
end OddContact
