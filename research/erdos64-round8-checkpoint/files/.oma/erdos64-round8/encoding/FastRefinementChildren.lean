import FullTurnRefinementTree
import FastCompatible
namespace FullTurnCertificate

def checkFastRefinementChildren {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n) :
    List OverlapPattern → List (AssignmentTree n) → Bool
  | [],children => children.isEmpty
  | p::patterns,children =>
      let a := patternAssignment F.face p
      if fastCompatibleBool S m F.support a then
        let next := mergeAssignment m a
        if prune (F.nextSupport,next) then
          match children with
          | [] => false
          | child::children => assignmentEqBool next child.assignment &&
              checkFastRefinementChildren prune S m F patterns children
        else checkFastRefinementChildren prune S m F patterns children
      else checkFastRefinementChildren prune S m F patterns children

theorem checkFastRefinementChildren_eq {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n)
    (patterns : List OverlapPattern) (children : List (AssignmentTree n)) :
    checkFastRefinementChildren prune S m F patterns children=
      checkRefinementChildren prune S m F patterns children := by
  induction patterns generalizing children with
  | nil => rfl
  | cons p patterns ih =>
    by_cases hc : Compatible S m F.support (patternAssignment F.face p)
    · have hb := (fastCompatibleBool_iff S m F.support (patternAssignment F.face p)).mpr hc
      simp only [checkFastRefinementChildren,checkRefinementChildren,if_pos hc,hb,↓reduceIte]
      cases hp : prune (F.nextSupport,mergeAssignment m (patternAssignment F.face p)) <;>
        cases children <;> simp only [Bool.false_eq_true,↓reduceIte,ih]
    · have hb : fastCompatibleBool S m F.support (patternAssignment F.face p)=false := by
        cases h : fastCompatibleBool S m F.support (patternAssignment F.face p) with
        | false => rfl
        | true => exact False.elim (hc ((fastCompatibleBool_iff _ _ _ _).mp h))
      simp only [checkFastRefinementChildren,checkRefinementChildren,if_neg hc,hb,
        Bool.false_eq_true,↓reduceIte,ih]

#print axioms checkFastRefinementChildren_eq
end FullTurnCertificate
