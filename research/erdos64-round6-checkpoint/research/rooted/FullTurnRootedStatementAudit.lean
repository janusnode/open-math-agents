import FullTurnRootedPatterns

namespace FullTurnCertificate
open Fin.NatCast

/-! The optimization preserves every actual pattern for an arbitrary anchor
choice. This expected type expands the Fits assumptions explicitly. -/
example {U : Type*} [DecidableEq U] (contact m : Fin 12 → Option U)
    (S : Finset U) (A : Fin 12 → U) (p : OverlapPattern)
    (hrecorded : ∀ i u, m i=some u → u∈S)
    (hfit : ∀ i u, u∈S → (contact i=some u ↔ m i=some u))
    (hpattern : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j)
    (fallback : List OverlapPattern) (hfull : p∈fallback)
    (anchor : Option (Fin 12 × Fin 12)) :
    p∈anchoredOverlapPatterns fallback A m anchor :=
  mem_anchoredOverlapPatterns ⟨hrecorded,hfit⟩ A p hpattern fallback hfull anchor

/-- The24 candidates are themselves genuine anchored patterns, so the
smaller domain is exact rather than merely an overapproximation. -/
theorem rootedOverlapPatterns_valid {i j : Fin 12} {p : OverlapPattern}
    (h : p∈rootedOverlapPatterns i j) : OverlapRel p i j := by
  unfold rootedOverlapPatterns at h
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨flip,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  have hbound : d.val≤overlapLength k := by simpa only [List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq] using hd
  have hcancel : i-(i-(d.val : Fin 12))=(d.val : Fin 12) := by abel
  change (i-(i-(d.val : Fin 12))).val≤overlapLength k ∧
    j=DodecagonTheta.reindex (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12))
      flip (i-(i-(d.val : Fin 12)))
  rw [hcancel]
  constructor
  · have hd12 : d.val<12 := by have := d.isLt; omega
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hd12] using hbound
  · cases flip <;> simp [DodecagonTheta.reindex]

theorem rootedOverlapPatterns_exact {i j : Fin 12} {p : OverlapPattern} :
    p∈rootedOverlapPatterns i j ↔ OverlapRel p i j :=
  ⟨rootedOverlapPatterns_valid,mem_rootedOverlapPatterns⟩

#print axioms rootedOverlapPatterns_exact
end FullTurnCertificate
