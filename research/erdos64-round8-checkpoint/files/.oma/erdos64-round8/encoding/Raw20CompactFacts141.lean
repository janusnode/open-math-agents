import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup141 : List (PooledRefinementJob 48) := [raw20CompactJob3479,raw20CompactJob3482,raw20CompactJob3485,raw20CompactJob3488]
theorem raw20_compact_checked_141 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup141=true := by decide +kernel
#print axioms raw20_compact_checked_141
end FullTurnCertificate
