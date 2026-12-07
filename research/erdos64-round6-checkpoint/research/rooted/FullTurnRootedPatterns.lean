import FullTurnPatternMerge

/-! A guarded24-pattern domain is complete whenever one actual old contact
is known. A missing or invalid anchor uses the supplied complete fallback.
The heuristic that picks an anchor carries no mathematical trust. -/

namespace FullTurnCertificate
open Fin.NatCast

def rootedOverlapPatterns (i j : Fin 12) : List OverlapPattern :=
  (List.finRange 3).flatMap (fun k =>
    [false,true].flatMap (fun flip =>
      ((List.finRange 7).filter (fun d => decide (d.val≤overlapLength k))).map
        (fun d => some (i-(d.val : Fin 12),
          (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12)),flip,k))))

/-- Every complete pattern containing the anchored contact is among the24
rooted candidates. The empty-overlap pattern cannot contain an anchor. -/
theorem mem_rootedOverlapPatterns {p : OverlapPattern} {i j : Fin 12}
    (h : OverlapRel p i j) : p∈rootedOverlapPatterns i j := by
  cases p with
  | none => exact False.elim h
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    change (i-t).val≤overlapLength k ∧ j=DodecagonTheta.reindex s flip (i-t) at h
    have hk : ∀ k : Fin 3, overlapLength k≤6 := by decide
    let d : Fin 7 := ⟨(i-t).val,by have := hk k; omega⟩
    have hd : d.val≤overlapLength k := h.1
    have hcast : (d.val : Fin 12)=i-t := by simp [d]
    have ht : i-(d.val : Fin 12)=t := by rw [hcast]; abel
    have hs : (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12))=s := by
      rw [hcast]
      have hj := h.2
      cases flip
      · change j=s+(i-t) at hj
        change j-(i-t)=s
        rw [hj]
        abel
      · change j=s-(i-t) at hj
        change j+(i-t)=s
        rw [hj]
        abel
    unfold rootedOverlapPatterns
    apply List.mem_flatMap.mpr
    refine ⟨k,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    apply List.mem_map.mpr
    refine ⟨d,?_,?_⟩
    · simp [hd]
    · rw [ht,hs]

theorem rootedOverlapPatterns_length (i j : Fin 12) :
    (rootedOverlapPatterns i j).length=24 := by
  decide +revert

def anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    (fallback : List OverlapPattern) (A : Fin 12 → U)
    (m : Fin 12 → Option U) (anchor : Option (Fin 12 × Fin 12)) : List OverlapPattern :=
  match anchor with
  | none => fallback
  | some (i,j) => if m i=some (A j) then rootedOverlapPatterns i j else fallback

/-- A guarded anchor preserves every actual pattern for any anchor choice.
The supplied fallback need only contain this actual pattern. -/
theorem mem_anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    {contact : Fin 12 → Option U} {S : Finset U} {m : Fin 12 → Option U}
    (hm : Fits contact S m) (A : Fin 12 → U) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j)
    (fallback : List OverlapPattern) (hfull : p∈fallback)
    (anchor : Option (Fin 12 × Fin 12)) :
    p∈anchoredOverlapPatterns fallback A m anchor := by
  cases anchor with
  | none => exact hfull
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases ha : m i=some (A j)
    · simp only [anchoredOverlapPatterns,if_pos ha]
      apply mem_rootedOverlapPatterns
      apply (hp i j).mp
      exact (hm.2 i (A j) (hm.1 i (A j) ha)).mpr ha
    · simpa only [anchoredOverlapPatterns,if_neg ha] using hfull

#print axioms mem_rootedOverlapPatterns
#print axioms mem_anchoredOverlapPatterns
#print axioms rootedOverlapPatterns_length
end FullTurnCertificate
