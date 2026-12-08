import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup61 : List (PooledRefinementJob 48) := [raw19CompactJob4841,raw19CompactJob4851,raw19CompactJob4861,raw19CompactJob4868]
theorem raw19_compact_checked_61 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup61=true := by decide +kernel
#print axioms raw19_compact_checked_61
end FullTurnCertificate
