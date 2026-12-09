import OddGraphEnumeration
import DistinctSupportIncidence
/-! Fresh actual support selection and matching-edge orientation for a literal
finite row. Counts concern vertex supports, never cycle parametrizations. -/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open Fin.NatCast

theorem new_cycle_outside_faces_of_family {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} {x center : U} {k m : ℕ}
    (family : SupportFamily H x k) (f : H.Copy G)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (faces : List ((cycleGraph 12).Copy H))
    (known : Fin m → (cycleGraph 12).Copy H) (hsmall : m<k)
    (hknown : ∀ A∈faces, center∈Set.range A →
      ∃ j : Fin m, Set.range A=Set.range (known j)) :
    ∃ C : (cycleGraph 12).Copy G, f center∈Set.range C ∧
      ∀ A∈faces, Set.range C≠Set.range (f.comp A) := by
  obtain ⟨C,hC,hnew⟩ := family.patch_forces_new f hvt (f center)
    (fun j => f.comp (known j)) hsmall
  refine ⟨C,hC,?_⟩
  intro A hA heq
  have hcenter : center∈Set.range A := by
    apply (mem_comp_range_iff f A center).mp
    rw [←heq]
    exact hC
  obtain ⟨j,hj⟩ := hknown A hA hcenter
  exact hnew j (heq.trans ((ranges_comp_eq_iff f A (known j)).mpr hj))

/-- Orient a shortest cycle so that its first edge is the actual canonical
matching edge directed toward the selected center. -/
theorem orient_at_matching_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (center : V) (hc : center∈Set.range C) :
    ∃ E : (cycleGraph 12).Copy G,
      Set.range E=Set.range C ∧ E 0=mate hm center ∧ E 1=center ∧
      mate hm (E 0)=E 1 := by
  obtain ⟨i,hi⟩ := hc
  rcases mate_on_cycle hm hmin C i with h | h
  · let E := DodecagonTheta.reparam C (i+1) true
    have h0 : E 0=mate hm center := by
      change C (DodecagonTheta.reindex (i+1) true 0)=mate hm center
      simp only [DodecagonTheta.reindex,ite_true,sub_zero]
      rw [←hi,h]
    have h1 : E 1=center := by
      change C (DodecagonTheta.reindex (i+1) true 1)=center
      simp only [DodecagonTheta.reindex,ite_true,add_sub_cancel_right]
      exact hi
    refine ⟨E,DodecagonTheta.range_reparam C (i+1) true,h0,h1,?_⟩
    rw [h0,h1]
    exact mate_involution hm hvt center
  · let E := DodecagonTheta.reparam C (i+11) false
    have h0 : E 0=mate hm center := by
      change C (DodecagonTheta.reindex (i+11) false 0)=mate hm center
      simp only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte,add_zero]
      rw [←hi,h]
    have h1 : E 1=center := by
      change C (DodecagonTheta.reindex (i+11) false 1)=center
      simp only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte]
      have he : ∀ j : Fin 12, j+11+1=j := by decide
      rw [he i]
      exact hi
    refine ⟨E,DodecagonTheta.range_reparam C (i+11) false,h0,h1,?_⟩
    rw [h0,h1]
    exact mate_involution hm hvt center

/-- A fixed finite support family and a smaller complete recorded family at
the selected center force a genuinely new matched C12, in the actual G. -/
theorem fresh_matched_cycle {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {x center anchor : U} {k m : ℕ}
    (hm : HasMate G) (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (family : SupportFamily H x k) (f : H.Copy G)
    (hanchor : mate hm (f center)=f anchor)
    (faces : List ((cycleGraph 12).Copy H))
    (known : Fin m → (cycleGraph 12).Copy H) (hsmall : m<k)
    (hknown : ∀ A∈faces, center∈Set.range A →
      ∃ j : Fin m, Set.range A=Set.range (known j)) :
    ∃ E : (cycleGraph 12).Copy G,
      E 0=f anchor ∧ E 1=f center ∧ mate hm (E 0)=E 1 ∧
      ∀ A∈faces, Set.range E≠Set.range (f.comp A) := by
  obtain ⟨C,hC,hnew⟩ := new_cycle_outside_faces_of_family family f hvt faces known hsmall hknown
  obtain ⟨E,hEC,h0,h1,hmatch⟩ := orient_at_matching_edge hm hvt hmin C (f center) hC
  refine ⟨E,h0.trans hanchor,h1,hmatch,?_⟩
  intro A hA he
  exact hnew A hA (hEC.symm.trans he)

#print axioms fresh_matched_cycle
end OddContact
