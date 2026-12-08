import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup41 : List (PooledRefinementJob 48) := [raw19CompactJob3074,raw19CompactJob3117,raw19CompactJob3138,raw19CompactJob3163]
theorem raw19_compact_checked_41 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup41=true := by decide +kernel
#print axioms raw19_compact_checked_41
end FullTurnCertificate
