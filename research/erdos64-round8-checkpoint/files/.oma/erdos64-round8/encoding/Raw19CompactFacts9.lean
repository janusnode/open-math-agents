import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup9 : List (PooledRefinementJob 48) := [raw19CompactJob1056,raw19CompactJob1064,raw19CompactJob1090,raw19CompactJob1098]
theorem raw19_compact_checked_9 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup9=true := by decide +kernel
#print axioms raw19_compact_checked_9
end FullTurnCertificate
