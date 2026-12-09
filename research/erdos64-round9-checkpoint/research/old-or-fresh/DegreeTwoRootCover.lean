import DegreeTwoOldCases
import RootCaseCover

namespace OldOrFresh.DegreeTwoCase
open SimpleGraph OddContact
open Fin.NatCast

/-- Exact two-row cover for the sole unsaturated source, after the old cases
have been positively rejected: K11 is either old nonmate0 or fresh neighbor30. -/
theorem fresh_star_root_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : freshGraph.Copy G) (E : (cycleGraph 12).Copy G)
    (h0 : E 0 = f 4) (h1 : E 1 = f 5) :
    (E 11 = f 0 ∧ RootExact f E
      (rowRootSupport (4 : Fin 31) 5 0 30) (rowRootAssignment (4 : Fin 31) 5 0)) ∨
    (E 11 = f 30 ∧ RootExact f E
      (rowRootSupport (4 : Fin 31) 5 30 0) (rowRootAssignment (4 : Fin 31) 5 30)) :=
  both_root_cases_cover hdeg hmin f E (4 : Fin 31) 5 0 30
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1

/-- Bottom-up attachment point. The fresh-star closure must be supplied by
the two concrete row theorems; it is not an assumed theorem of this module. -/
theorem close_seed_from_fresh {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (avoid : AvoidsBadWitnesses G)
    (hclosed : ¬Nonempty (freshGraph.Copy G)) : ¬Nonempty (seedGraph.Copy G) := by
  rintro ⟨f⟩
  exact hclosed (fresh_star_of_seed_copy G hdeg avoid f)

#print axioms fresh_star_root_cases
#print axioms close_seed_from_fresh
end OldOrFresh.DegreeTwoCase
