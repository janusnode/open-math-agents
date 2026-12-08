import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup55 : List (PooledRefinementJob 48) := [raw19CompactJob4608,raw19CompactJob4616,raw19CompactJob4627,raw19CompactJob4635]
theorem raw19_compact_checked_55 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup55=true := by decide +kernel
#print axioms raw19_compact_checked_55
end FullTurnCertificate
