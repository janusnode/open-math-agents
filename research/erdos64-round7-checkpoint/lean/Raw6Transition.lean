import Raw6FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw6NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw6CertificateChars : List Char := ['D','C','2','D','X','b','C','W','0','B','A','9','8','7','P','O','N','M','L','1','2','3','j','i','h','g','f','e','d','c','X','C','D','E','F','G','H','I','J','K','C','W','0','B','A','9','8','7','P','O','N','M','L','1','2','3','j','i','h','g','T','U','V','W','X','C','D','E','F','G','H','I','J','K','C','W','0','1','2','3','j','i','h','g','f','e','d','c','D','C','X','W','V','U','T','S','R','Q','L','M','N','O','P','7','8','9','A','B','C','W','0','1','2','3','j','i','h','g','H','G','F','E','D','C','X','W','V','U','T','S','R','Q','L','M','N','O','P','7','8','9','A','B','D','C','2','D','X','b','C','W','0','B','A','9','8','7','P','O','N','M','L','1','2','3','4','i','h','g','f','e','d','c','X','C','D','E','F','G','H','I','J','K','C','G','4','5','6','7','P','O','N','M','L','Q','R','S','T','g','h','i','C','W','0','1','2','3','4','i','h','g','f','e','d','c','D','C','X','W','V','U','T','S','R','Q','L','M','N','O','P','7','8','9','A','B','C','G','0','B','A','9','8','7','6','5','4','i','h','g','H','I','J','K']
def raw6FastRoot : Fin 12 → Option (Fin 34) := patchRootAssignment rawPatch6 rawPatch6_positive
def raw6FastFaces : List (Fin 12 → Fin 34) := patchFaceFunctions rawPatch6 rawPatch6_positive
def raw6FastEnumeration : List (PartialState (Fin 34)) :=
  enumerateStates (extensionPruneBool raw6FastNeighbors raw6FastOracle)
    (assignmentSupport raw6FastRoot) raw6FastRoot raw6FastFaces

theorem raw6_fast_checked :
    checkStates raw6NextTargets rawPatch6.target.edges raw6FastEnumeration
      raw6CertificateChars=some [] := by
  unfold raw6FastEnumeration
  rw [checkEnumeration_eq,raw6_edge_values]
  decide +kernel

theorem raw6_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw6NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch6 rawPatch6_positive
    raw6FastNeighbors raw6FastOracle raw6_fast_neighbors_valid raw6_fast_oracle_valid
    raw6NextTargets raw6CertificateChars raw6_fast_checked f

#print axioms raw6_fast_checked
#print axioms raw6_transition
end FullTurnCertificate
