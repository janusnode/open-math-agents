import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup46 : List (PooledRefinementJob 48) := [raw19CompactJob3798,raw19CompactJob3848,raw19CompactJob3874,raw19CompactJob3909]
theorem raw19_compact_checked_46 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup46=true := by decide +kernel
#print axioms raw19_compact_checked_46
end FullTurnCertificate
