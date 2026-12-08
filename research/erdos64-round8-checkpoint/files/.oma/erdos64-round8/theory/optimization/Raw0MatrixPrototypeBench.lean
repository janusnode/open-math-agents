import CachedStage0
import MatrixCompatiblePrototype
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw0_matrix_prototype_checked :
    foldMatrixPrototype
      (cachedFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (literalArcPrune raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel
#print axioms raw0_matrix_prototype_checked
end FullTurnCertificate
