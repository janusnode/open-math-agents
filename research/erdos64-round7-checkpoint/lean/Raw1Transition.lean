import Raw1FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1CertificateChars : List Char := ['D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','C','W','0','1','L','M','U','V','W','X','Y','Z','a','3','2','C','D','E','F','G','H','I','J','K','e','f','g','h','i','j','k','l','T','B','T','3','0','1','2','3','4','5','6','7','8','9','A','B','0','1','2','3','a','Z','Y','X','g','f','e','K','C','G','3','4','5','6','7','8','9','A','B','T','l','k','j','Y','Z','a','C','G','3','4','5','6','7','8','9','A','B','T','l','k','X','Y','Z','a','C','G','3','4','5','6','7','8','9','A','B','T','l','k','X','Y','Z','a','C','W','0','1','L','M','U','V','W','X','Y','Z','a','3','2','C','D','E','F','G','H','I','J','K','e','f','g','h','P','Q','R','S','T','B','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','D','B','0','A','T','m','C','W','2','3','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','l','k','j','i','h','g','f','J','I','H','G','F','E','D','C','C','G','2','3','a','Z','Y','X','g','f','J','I','H','G','F','E','D','C','C','G','2','3','a','Z','Y','X','g','f','J','I','H','G','F','E','D','C','C','G','2','3','a','Z','Y','h','g','f','J','I','H','G','F','E','D','C','C','G','3','4','5','6','7','8','9','A','B','T','l','k','X','Y','Z','a','T','3','1','0','K','J','I','H','G','F','E','D','C','2','1','0','K','J','f','g','h','P','O','N','M','L','D','B','0','A','T','m','T','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','T','l','k','j','F','E','D','C','C','W','0','1','L','M','U','V','W','X','Y','Z','a','3','2','C','D','E','F','G','H','I','J','K','e','f','g','h','i','j','k','l','A','B','C','G','3','4','5','6','7','8','9','A','l','k','j','W','X','Y','Z','a','T','3','0','1','2','3','4','5','6','7','8','9','A','B','0','1','2','3','a','Z','Y','X','g','f','e','K','C','G','A','B','T','S','R','Q','P','O','N','M','U','V','W','X','k','l','C','G','A','B','T','S','R','Q','P','O','N','M','U','V','W','X','k','l','N','1','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','Q','R','S','T','U','V','W','X','Y','Z','a','f','g','h','i','j','k','l','C','G','2','3','a','Z','Y','X','g','f','J','I','H','G','F','E','D','C','C','G','2','3','a','Z','Y','X','g','f','J','I','H','G','F','E','D','C','C','G','2','3','a','Z','Y','h','g','f','J','I','H','G','F','E','D','C','C','G','A','B','T','S','R','Q','P','O','N','M','U','V','W','X','k','l','C','G','2','3','4','5','6','7','8','9','A','l','k','j','F','E','D','C','C','W','0','1','L','M','U','V','W','X','Y','Z','a','3','2','C','D','E','F','G','H','I','J','K','e','f','g','h','6','7','8','9','A','B','C','G','2','3','4','5','6','h','g','f','J','I','H','G','F','E','D','C']
def raw1FastRoot : Fin 12 → Option (Fin 37) := patchRootAssignment rawPatch1 rawPatch1_positive
def raw1FastFaces : List (Fin 12 → Fin 37) := patchFaceFunctions rawPatch1 rawPatch1_positive
def raw1FastEnumeration : List (PartialState (Fin 37)) :=
  enumerateStates (extensionPruneBool raw1FastNeighbors raw1FastOracle)
    (assignmentSupport raw1FastRoot) raw1FastRoot raw1FastFaces

theorem raw1_fast_checked :
    checkStates raw1NextTargets rawPatch1.target.edges raw1FastEnumeration
      raw1CertificateChars=some [] := by
  unfold raw1FastEnumeration
  rw [checkEnumeration_eq,raw1_edge_values]
  decide +kernel

theorem raw1_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw1NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch1 rawPatch1_positive
    raw1FastNeighbors raw1FastOracle raw1_fast_neighbors_valid raw1_fast_oracle_valid
    raw1NextTargets raw1CertificateChars raw1_fast_checked f

#print axioms raw1_fast_checked
#print axioms raw1_transition
end FullTurnCertificate
