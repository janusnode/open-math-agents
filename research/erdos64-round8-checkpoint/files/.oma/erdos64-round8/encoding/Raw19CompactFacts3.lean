import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup3 : List (PooledRefinementJob 48) := [raw19CompactJob402,raw19CompactJob452,raw19CompactJob478,raw19CompactJob513]
theorem raw19_compact_checked_3 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup3=true := by decide +kernel
#print axioms raw19_compact_checked_3
end FullTurnCertificate
