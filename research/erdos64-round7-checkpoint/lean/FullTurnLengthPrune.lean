import FullTurnPruneOrder

/-! A scalar summary rejects impossible arc lengths before constructing or
inspecting old paths. Every positive summary must be the exact length of the
existing verified oracle output. The added check is provably redundant. -/
namespace FullTurnCertificate

def LengthSummaryValid {U : Type*}
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ) : Prop :=
  ∀u v d, lengths u v=some d →
    ∃p, oracle u v=some p ∧ p.length-1=d

def lengthPairBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
      let d := (j-i).val
      if d≤6 then
        match lengths u v with
        | none => true
        | some length => if length+d<12 then decide (length=d) else true
      else true
  | _,_ => true

def lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (lengthPairBool lengths m i))

theorem lengthPairBool_of_metricPairBool {U : Type*} [DecidableEq U]
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ)
    (hsound : LengthSummaryValid oracle lengths) (m : Fin 12 → Option U) (i j : Fin 12)
    (h : metricPairBool oracle m i j=true) : lengthPairBool lengths m i j=true := by
  cases hi : m i with
  | none => simp [lengthPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [lengthPairBool,hi,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases hl : lengths u v with
        | none => simp [lengthPairBool,hi,hj,hd,hl]
        | some length =>
          by_cases hs : length+(j-i).val<12
          · obtain ⟨p,hp,hlen⟩ := hsound u v length hl
            have hh : decide (length=(j-i).val)=true := by
              simp only [metricPairBool,hi,hj,hd,hp,hlen,hs,↓reduceIte,Bool.and_eq_true] at h
              exact h.1
            simpa only [lengthPairBool,hi,hj,hd,hl,hs,↓reduceIte] using hh
          · simp [lengthPairBool,hi,hj,hd,hl,hs]
      · simp [lengthPairBool,hi,hj,hd]

theorem lengthPruneBool_of_metricPruneBool {U : Type*} [DecidableEq U]
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ)
    (hsound : LengthSummaryValid oracle lengths) (m : Fin 12 → Option U)
    (h : metricPruneBool oracle m=true) : lengthPruneBool lengths m=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  exact lengthPairBool_of_metricPairBool oracle lengths hsound m i j
    ((List.all_eq_true.mp ((List.all_eq_true.mp h) i hi)) j hj)

def lengthFirstPrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (oracle : U → U → Option (List U))
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2 &&
    metricPruneBool oracle state.2 && degreePruneBool neighbors state.2

theorem extensionPruneBool_lengthFirst {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (oracle : U → U → Option (List U))
    (lengths : U → U → Option ℕ) (hsound : LengthSummaryValid oracle lengths) :
    extensionPruneBool neighbors oracle=lengthFirstPrune neighbors oracle lengths := by
  funext state
  cases hm : metricPruneBool oracle state.2 with
  | false => simp [extensionPruneBool,lengthFirstPrune,hm]
  | true =>
    have hl := lengthPruneBool_of_metricPruneBool oracle lengths hsound state.2 hm
    cases hd : degreePruneBool neighbors state.2 <;>
      simp [extensionPruneBool,lengthFirstPrune,hm,hl,hd]

#print axioms lengthPruneBool_of_metricPruneBool
#print axioms extensionPruneBool_lengthFirst
end FullTurnCertificate
