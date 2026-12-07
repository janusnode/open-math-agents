import Raw2FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2CertificateChars : List Char := ['D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','C','W','0','1','L','U','V','W','X','Y','Z','a','b','C','2','3','4','5','6','7','8','9','A','B','T','m','l','k','j','i','h','g','f','K','C','G','C','D','E','F','G','H','I','J','K','f','g','h','Y','Z','a','b','C','G','C','D','E','F','G','H','I','J','K','f','g','h','Y','Z','a','b','C','G','C','D','E','F','G','H','I','J','K','f','g','h','i','Z','a','b','C','G','L','M','N','O','P','Q','R','S','T','m','l','Y','X','W','V','U','C','W','0','1','L','U','V','W','X','Y','Z','a','b','C','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','i','h','g','f','K','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','C','W','0','1','L','U','V','W','X','Y','Z','a','b','C','2','3','4','5','6','7','8','9','A','B','T','m','l','k','j','i','h','g','J','K','C','G','L','M','N','O','P','Q','R','S','T','m','l','k','X','W','V','U','C','W','0','1','L','U','V','W','X','Y','Z','k','l','m','T','B','A','9','8','7','6','5','4','3','2','C','D','E','F','G','H','I','J','K','C','G','L','M','N','O','P','Q','R','S','T','m','l','Y','X','W','V','U','C','G','C','D','E','F','G','H','I','J','g','h','i','X','Y','Z','a','b','C','W','0','1','L','U','V','W','X','Y','Z','a','b','C','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','i','h','g','J','K','D','B','0','A','T','n','C','W','0','1','L','U','V','W','X','Y','Z','a','b','C','2','3','4','5','6','7','8','9','A','B','T','m','l','k','F','G','H','I','J','K','C','W','0','1','2','C','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','m','l','k','j','i','h','g','f','K','C','G','C','D','E','F','G','H','I','J','K','f','g','h','Y','Z','a','b','C','G','2','3','4','5','6','7','8','9','A','m','l','k','Z','a','b','C','C','G','2','3','4','5','6','7','8','9','A','m','l','Y','Z','a','b','C','C','G','2','3','4','5','6','7','8','9','A','m','l','Y','Z','a','b','C','C','W','0','1','2','C','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','m','l','k','j','i','h','g','J','K','T','3','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','A','m','l','k','X','W','V','U','L','C','G','2','3','4','5','6','7','8','9','A','m','l','k','Z','a','b','C','C','G','2','3','4','5','6','7','8','9','A','m','l','Y','Z','a','b','C','C','G','2','3','4','5','6','7','8','9','A','m','l','Y','Z','a','b','C','C','G','2','3','4','5','6','7','8','9','A','m','l','k','F','E','D','C','C','W','0','1','2','C','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','9','8','7','6','i','h','g','f','K','C','G','2','3','4','5','6','i','h','g','J','I','H','G','F','E','D','C']
def raw2FastRoot : Fin 12 → Option (Fin 38) := patchRootAssignment rawPatch2 rawPatch2_positive
def raw2FastFaces : List (Fin 12 → Fin 38) := patchFaceFunctions rawPatch2 rawPatch2_positive
def raw2FastEnumeration : List (PartialState (Fin 38)) :=
  enumerateStates (extensionPruneBool raw2FastNeighbors raw2FastOracle)
    (assignmentSupport raw2FastRoot) raw2FastRoot raw2FastFaces

theorem raw2_fast_checked :
    checkStates raw2NextTargets rawPatch2.target.edges raw2FastEnumeration
      raw2CertificateChars=some [] := by
  unfold raw2FastEnumeration
  rw [checkEnumeration_eq,raw2_edge_values]
  decide +kernel

theorem raw2_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw2NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch2 rawPatch2_positive
    raw2FastNeighbors raw2FastOracle raw2_fast_neighbors_valid raw2_fast_oracle_valid
    raw2NextTargets raw2CertificateChars raw2_fast_checked f

#print axioms raw2_fast_checked
#print axioms raw2_transition
end FullTurnCertificate
