import Raw3FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3CertificateChars : List Char := ['D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','C','W','0','1','L','M','U','V','W','X','Y','Z','a','C','2','3','4','5','6','7','8','9','A','B','T','l','k','j','i','h','g','f','e','K','C','G','C','D','E','F','G','H','I','J','K','e','f','g','X','Y','Z','a','C','G','C','D','E','F','G','H','I','J','K','e','f','g','X','Y','Z','a','C','G','C','D','E','F','G','H','I','J','K','e','f','g','h','Y','Z','a','C','W','0','1','L','M','N','O','P','Q','R','S','T','B','A','9','8','7','6','5','4','3','2','C','a','Z','Y','X','W','h','g','f','e','K','C','W','0','1','L','M','U','V','W','X','Y','Z','a','C','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','h','g','f','e','K','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','C','W','0','1','L','M','U','V','W','X','Y','Z','a','C','2','3','4','5','6','7','8','9','A','B','T','l','k','j','i','h','g','f','J','K','C','W','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','O','N','M','U','V','W','X','g','f','J','I','H','G','F','E','D','C','C','G','M','N','O','P','Q','R','S','T','l','k','j','Y','X','W','V','U','T','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','T','l','k','X','Y','Z','a','C','C','G','C','D','E','F','G','H','I','J','f','g','h','W','X','Y','Z','a','C','W','0','1','L','M','U','V','W','X','Y','Z','a','C','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','h','g','f','J','K','D','B','0','A','T','m','C','W','0','1','L','M','U','V','W','X','Y','Z','a','C','2','3','4','5','6','7','8','9','A','B','T','l','k','j','F','G','H','I','J','K','N','2','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','Q','R','S','T','U','V','W','X','Y','Z','a','e','f','g','h','i','j','k','l','C','G','A','B','T','S','R','Q','P','O','N','M','U','V','W','j','k','l','C','G','2','3','4','5','6','7','8','9','A','l','k','j','Y','Z','a','C','C','G','2','3','4','5','6','7','8','9','A','l','k','X','Y','Z','a','C','C','G','2','3','4','5','6','7','8','9','A','l','k','X','Y','Z','a','C','C','W','A','B','T','S','R','Q','P','O','N','M','U','V','W','X','Y','Z','a','C','D','E','F','G','H','I','J','f','g','h','i','j','k','l','C','G','A','B','T','S','R','Q','P','O','N','M','U','V','W','j','k','l','C','G','2','3','4','5','6','7','8','9','A','l','k','j','Y','Z','a','C','C','G','2','3','4','5','6','7','8','9','A','l','k','X','Y','Z','a','C','C','G','2','3','4','5','6','7','8','9','A','l','k','X','Y','Z','a','C','C','G','2','3','4','5','6','7','8','9','A','l','k','j','F','E','D','C','T','3','2','1','0','K','e','f','g','h','6','5','4','3','2','1','0','K','J','I','H','G','F','E','D','C','C','G','2','3','4','5','6','h','g','f','J','I','H','G','F','E','D','C']
def raw3FastRoot : Fin 12 → Option (Fin 37) := patchRootAssignment rawPatch3 rawPatch3_positive
def raw3FastFaces : List (Fin 12 → Fin 37) := patchFaceFunctions rawPatch3 rawPatch3_positive
def raw3FastEnumeration : List (PartialState (Fin 37)) :=
  enumerateStates (extensionPruneBool raw3FastNeighbors raw3FastOracle)
    (assignmentSupport raw3FastRoot) raw3FastRoot raw3FastFaces

theorem raw3_fast_checked :
    checkStates raw3NextTargets rawPatch3.target.edges raw3FastEnumeration
      raw3CertificateChars=some [] := by
  unfold raw3FastEnumeration
  rw [checkEnumeration_eq,raw3_edge_values]
  decide +kernel

theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch3 rawPatch3_positive
    raw3FastNeighbors raw3FastOracle raw3_fast_neighbors_valid raw3_fast_oracle_valid
    raw3NextTargets raw3CertificateChars raw3_fast_checked f

#print axioms raw3_fast_checked
#print axioms raw3_transition
end FullTurnCertificate
