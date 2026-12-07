import Raw7FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw7NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw7CertificateChars : List Char := ['C','W','0','1','2','3','4','5','6','7','P','O','N','M','L','Q','R','S','T','G','H','I','J','K','X','Y','Z','a','b','c','d','e','f','B','C','W','0','1','2','C','D','E','F','G','T','S','R','Q','L','M','N','O','P','7','8','9','A','B','f','e','d','c','b','a','Z','Y','J','K','C','W','0','1','2','3','4','5','6','7','P','O','N','M','L','Q','R','S','T','G','H','I','J','K','X','Y','Z','a','b','c','d','e','A','B','N','5','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','Q','R','S','T','Y','Z','a','b','c','d','e']
def raw7FastRoot : Fin 12 → Option (Fin 30) := patchRootAssignment rawPatch7 rawPatch7_positive
def raw7FastFaces : List (Fin 12 → Fin 30) := patchFaceFunctions rawPatch7 rawPatch7_positive
def raw7FastEnumeration : List (PartialState (Fin 30)) :=
  enumerateStates (extensionPruneBool raw7FastNeighbors raw7FastOracle)
    (assignmentSupport raw7FastRoot) raw7FastRoot raw7FastFaces

theorem raw7_fast_checked :
    checkStates raw7NextTargets rawPatch7.target.edges raw7FastEnumeration
      raw7CertificateChars=some [] := by
  unfold raw7FastEnumeration
  rw [checkEnumeration_eq,raw7_edge_values]
  decide +kernel

theorem raw7_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw7NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch7 rawPatch7_positive
    raw7FastNeighbors raw7FastOracle raw7_fast_neighbors_valid raw7_fast_oracle_valid
    raw7NextTargets raw7CertificateChars raw7_fast_checked f

#print axioms raw7_fast_checked
#print axioms raw7_transition
end FullTurnCertificate
