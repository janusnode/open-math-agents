import Raw4FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4CertificateChars : List Char := ['D','B','0','A','T','j','C','W','0','1','L','U','V','W','X','G','F','E','D','C','2','3','4','5','6','7','8','9','A','B','T','i','h','g','f','e','d','c','b','K','C','W','0','1','L','U','V','W','X','G','F','E','D','C','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','e','d','c','b','K','D','B','0','A','T','j','C','W','0','1','L','U','V','W','X','G','F','E','D','C','2','3','4','5','6','7','8','9','A','B','T','i','h','g','f','e','d','c','J','K','C','G','G','H','I','J','c','d','e','P','O','N','M','L','U','V','W','X','C','W','0','1','2','C','D','E','F','G','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','i','h','g','f','e','d','c','b','K','C','W','0','1','2','C','D','E','F','G','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','i','h','g','f','e','d','c','J','K','C','W','0','1','2','C','D','E','F','G','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','9','8','7','6','e','d','c','b','K','C','G','2','3','4','5','6','e','d','c','J','I','H','G','F','E','D','C']
def raw4FastRoot : Fin 12 → Option (Fin 34) := patchRootAssignment rawPatch4 rawPatch4_positive
def raw4FastFaces : List (Fin 12 → Fin 34) := patchFaceFunctions rawPatch4 rawPatch4_positive
def raw4FastEnumeration : List (PartialState (Fin 34)) :=
  enumerateStates (extensionPruneBool raw4FastNeighbors raw4FastOracle)
    (assignmentSupport raw4FastRoot) raw4FastRoot raw4FastFaces

theorem raw4_fast_checked :
    checkStates raw4NextTargets rawPatch4.target.edges raw4FastEnumeration
      raw4CertificateChars=some [] := by
  unfold raw4FastEnumeration
  rw [checkEnumeration_eq,raw4_edge_values]
  decide +kernel

theorem raw4_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw4NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch4 rawPatch4_positive
    raw4FastNeighbors raw4FastOracle raw4_fast_neighbors_valid raw4_fast_oracle_valid
    raw4NextTargets raw4CertificateChars raw4_fast_checked f

#print axioms raw4_fast_checked
#print axioms raw4_transition
end FullTurnCertificate
