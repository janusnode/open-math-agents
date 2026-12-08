from pathlib import Path
HERE=Path(__file__).resolve().parent
old=(HERE/'ArcPrune.lean').read_text()
rows='['+','.join('('+str(i)+',['+','.join('('+str((i+d)%12)+','+str(d)+')' for d in range(1,7))+'])' for i in range(12))+']'
head='''import FullTurnHybridRefinement
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def literalArcRows : List (Fin 12 × List (Fin 12 × ℕ)) := '''+rows+'''

def literalArcPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  literalArcRows.all (fun row => match state.2 row.1 with
    | none => true
    | some u => row.2.all (fun entry =>
      match state.2 entry.1 with
      | none => true
      | some v => match lengths u v with
        | none => true
        | some length => if length+entry.2<12 then decide (length=entry.2) else true))

theorem literalArcPrune_of_lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (S : Finset U) (m : Fin 12 → Option U)
    (h : lengthPruneBool lengths m=true) : literalArcPrune lengths (S,m)=true := by
  have hvalid : ∀ row∈literalArcRows, ∀ entry∈row.2,
      (entry.1-row.1).val=entry.2 ∧ entry.2≤6 := by decide
  unfold literalArcPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro row hrow
  cases hu : m row.1 with
  | none => rfl
  | some u =>
    apply List.all_eq_true.mpr
    intro entry hentry
    obtain ⟨hd,hle⟩ := hvalid row hrow entry hentry
    have hp := List.all_eq_true.mp ((List.all_eq_true.mp h) row.1 (by simp)) entry.1 (by simp)
    cases hv : m entry.1 with
    | none => rfl
    | some v =>
      cases hl : lengths u v with
      | none => simp only [hl]
      | some length =>
        by_cases hs : length+entry.2<12
        · simp only [hl,if_pos hs,decide_eq_true_eq]
          simpa only [lengthPairBool,hu,hv,hd,if_pos hle,hl,if_pos hs,decide_eq_true_eq] using hp
        · simp only [hl,if_neg hs]

'''
tail=old[old.index('theorem arcPrune_sound'):]
tail=tail.replace('arcPrune','literalArcPrune').replace('of_arcFolded','of_literalArcFolded').replace('of_arcEvidence','of_literalArcEvidence')
(HERE/'ArcPruneLiteral.lean').write_text(head+tail)
