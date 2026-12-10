import OddLeafEvidence

/-! Positive covered-theta3 leaf certificates. Theta5 rejection requires its
explicit graph exclusion. No theta3 tag or matching hypothesis is present.
Active-label and basic-witness proofs reuse checked Janus round9 sources. -/
namespace CoveredContact
open SimpleGraph Function OddContact

def checkTheta5 (es : List (ℕ × ℕ)) : List Char → Option (List Char)
  | [] => none
  | tag::input => if tag='T' then do
      let (a,tail) ← readDigits 12 input
      let (b,rest) ← readDigits 12 tail
      if ThetaValid es 5 a b then pure rest else none
    else none

theorem theta5_of_checked {es : List (ℕ × ℕ)} {input rest : List Char}
    (h : checkTheta5 es input=some rest) : ∃ a b, ThetaValid es 5 a b := by
  cases input with
  | nil => simp [checkTheta5] at h
  | cons tag input =>
    by_cases ht : tag='T'
    · cases ha : readDigits 12 input with
      | none => simp [checkTheta5,ht,ha] at h
      | some pair =>
        rcases pair with ⟨a,tail⟩
        cases hb : readDigits 12 tail with
        | none => simp [checkTheta5,ht,ha,hb] at h
        | some pair =>
          rcases pair with ⟨b,tail⟩
          by_cases hv : ThetaValid es 5 a b
          · exact ⟨a,b,hv⟩
          · simp [checkTheta5,ht,ha,hb,hv] at h
    · simp [checkTheta5,ht] at h

def LeafEvidence (es : List (ℕ × ℕ)) (targets : List NextTarget) : Prop :=
  (∃ w : RejectionWitness, WitnessValid es w) ∨ (∃ a b, ThetaValid es 5 a b) ∨
  ∃ (index : ℕ) (target : NextTarget) (codes : List ℕ),
    targets[index]?=some target ∧ NextMapValid es target.vertexCount target.edges codes

def checkLeaf (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (List Char) :=
  match checkWitness es input with
  | some rest => some rest
  | none => match checkNext targets es input with
    | some (_,rest) => some rest
    | none => checkTheta5 es input

theorem leafEvidence_of_checked {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} (h : checkLeaf targets es input=some rest) :
    LeafEvidence es targets := by
  cases hw : checkWitness es input with
  | some tail =>
    obtain ⟨w,_,hv⟩ := checked_witness_exists hw
    exact Or.inl ⟨w,hv⟩
  | none =>
    cases hn : checkNext targets es input with
    | none =>
      have hh : checkTheta5 es input=some rest := by simpa [checkLeaf,hw,hn] using h
      exact Or.inr (Or.inl (theta5_of_checked hh))
    | some pair =>
      rcases pair with ⟨index,tail⟩
      obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
      exact Or.inr (Or.inr ⟨index,target,codes,ht,hv⟩)

theorem next_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5) (h : LeafEvidence es targets) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  rcases h with ⟨w,hw⟩ | ⟨a,b,htheta⟩ | ⟨index,target,codes,ht,hv⟩
  · exact False.elim (false_of_valid_witness R.labels R.injective R.adjacent avoid hw)
  · exact False.elim (h5 (clean_theta_of_valid R.labels R.injective R.adjacent htheta))
  · exact ⟨index,target,ht,⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩⟩

#print axioms theta5_of_checked
#print axioms leafEvidence_of_checked
#print axioms next_of_leafEvidence
end CoveredContact
