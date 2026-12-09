import OddFoldChecker

namespace OddLeafInterfaceAudit
open SimpleGraph OddContact
open Fin.NatCast

def labels12 : Fin 12 → ℕ := fun i => i.val
def known12 : List (List ℕ) := [List.range 12]
def edges16 : List (ℕ × ℕ) := List.ofFn (fun i : Fin 16 => (i.val,(i+1).val))

theorem parses_support_equality :
    checkLeaf [] [] known12 labels12 "K0".toList = some [] := by decide

theorem parses_degree_four :
    checkLeaf [] [(0,1),(0,2),(0,3),(0,4)] [] labels12 "D01234".toList = some [] := by decide

theorem parses_cycle16 :
    checkLeaf [] edges16 [] labels12 "CG0123456789ABCDEF".toList = some [] := by decide

theorem parses_next_map :
    checkLeaf [⟨2,[(0,1)]⟩] [(4,7)] [] labels12 "N047".toList = some [] := by decide

theorem theta_tag_is_not_a_rejection :
    checkLeaf [] [] [] labels12 "T3".toList = none := by decide

theorem exact_single_leaf_stream :
    foldStates (fun (_ : ℕ) => checkLeaf [] [] known12 labels12) [0] "K0".toList = some [] := by decide

theorem extra_tail_not_accepted :
    foldStates (fun (_ : ℕ) => checkLeaf [] [] known12 labels12) [0] "K0x".toList ≠ some [] := by decide

/-- Exact stream evidence can only be consumed with a genuine support
contradiction and target-forbiddance proof, both explicit here. -/
theorem checked_row_sound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {known : List (List ℕ)} {labels : Fin 12 → ℕ} {input : List Char}
    (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (hsame : KnownCodeSupport known labels → False) (hnext : ClosesTargets G targets)
    (h : checkLeaf targets es known labels input = some []) : False :=
  false_of_leafEvidence R avoid hsame hnext (leafEvidence_of_checked h)

#print axioms parses_support_equality
#print axioms parses_degree_four
#print axioms parses_cycle16
#print axioms parses_next_map
#print axioms extra_tail_not_accepted
#print axioms checked_row_sound
end OddLeafInterfaceAudit
