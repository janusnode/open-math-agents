import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup28 : List (PooledRefinementJob 48) := [raw20CompactJob397,raw20CompactJob400,raw20CompactJob403,raw20CompactJob406]
theorem raw20_compact_checked_28 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup28=true := by decide +kernel
#print axioms raw20_compact_checked_28
end FullTurnCertificate
