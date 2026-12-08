import ArcPruneLiteral
namespace FullTurnCertificate

def arcLengthMaskWord : ℕ := 0xffef38c20408102040

def arcMaskAllowed (length distance : ℕ) : Bool :=
  if length≤11 then arcLengthMaskWord.testBit (6*length+distance-1) else true

theorem arcMaskAllowed_correct (length distance : ℕ) (h1 : 1≤distance) (h6 : distance≤6) :
    arcMaskAllowed length distance=(if length+distance<12 then decide (length=distance) else true) := by
  by_cases hl : length≤11
  · interval_cases length <;> interval_cases distance <;> decide
  · have hh : ¬length+distance<12 := by omega
    simp only [arcMaskAllowed,if_neg hl,if_neg hh]

theorem arcMask_all_congr_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a∈l, f a=g a) : l.all f=l.all g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

def maskedLiteralArcPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  literalArcRows.all (fun row => match state.2 row.1 with
    | none => true
    | some u => row.2.all (fun entry =>
      match state.2 entry.1 with
      | none => true
      | some v => match lengths u v with
        | none => true
        | some length => arcMaskAllowed length entry.2))

theorem maskedLiteralArcPrune_eq {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) : maskedLiteralArcPrune lengths=literalArcPrune lengths := by
  have hvalid : ∀ row∈literalArcRows, ∀ entry∈row.2, 1≤entry.2 ∧ entry.2≤6 := by decide
  funext state
  unfold maskedLiteralArcPrune literalArcPrune
  apply arcMask_all_congr_mem
  intro row hrow
  cases hu : state.2 row.1 with
  | none => rfl
  | some u =>
    apply arcMask_all_congr_mem
    intro entry hentry
    cases hv : state.2 entry.1 with
    | none => rfl
    | some v =>
      dsimp only
      cases hl : lengths u v with
      | none => rfl
      | some length =>
        obtain ⟨h1,h6⟩ := hvalid row hrow entry hentry
        exact arcMaskAllowed_correct length entry.2 h1 h6

#print axioms arcMaskAllowed_correct
#print axioms maskedLiteralArcPrune_eq
end FullTurnCertificate
