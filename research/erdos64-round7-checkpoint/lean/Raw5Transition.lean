import Raw5FastInputs
import FullTurnFusedChecker
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw5NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw5CertificateChars : List Char := ['C','W','0','1','L','M','N','O','P','7','6','5','4','3','2','C','D','E','F','G','H','I','J','K','T','U','V','W','X','Y','Z','a','b','B','N','3','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','U','V','W','X','Y','Z','a','b','T','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','b','a','Z','Y','F','E','D','C','C','W','0','1','L','M','N','O','P','7','6','5','4','3','2','C','D','E','F','G','H','I','J','K','T','U','V','W','X','Y','Z','a','A','B','N','4','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','U','V','W','X','Y','Z','a','C','G','2','3','4','5','6','7','8','9','A','a','Z','Y','F','E','D','C']
def raw5FastRoot : Fin 12 → Option (Fin 26) := patchRootAssignment rawPatch5 rawPatch5_positive
def raw5FastFaces : List (Fin 12 → Fin 26) := patchFaceFunctions rawPatch5 rawPatch5_positive
def raw5FastEnumeration : List (PartialState (Fin 26)) :=
  enumerateStates (extensionPruneBool raw5FastNeighbors raw5FastOracle)
    (assignmentSupport raw5FastRoot) raw5FastRoot raw5FastFaces

theorem raw5_fast_checked :
    checkStates raw5NextTargets rawPatch5.target.edges raw5FastEnumeration
      raw5CertificateChars=some [] := by
  unfold raw5FastEnumeration
  rw [checkEnumeration_eq,raw5_edge_values]
  decide +kernel

theorem raw5_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw5NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch5 rawPatch5_positive
    raw5FastNeighbors raw5FastOracle raw5_fast_neighbors_valid raw5_fast_oracle_valid
    raw5NextTargets raw5CertificateChars raw5_fast_checked f

#print axioms raw5_fast_checked
#print axioms raw5_transition
end FullTurnCertificate
