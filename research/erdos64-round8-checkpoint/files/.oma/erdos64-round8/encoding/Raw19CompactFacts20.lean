import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup20 : List (PooledRefinementJob 48) := [raw19CompactJob1474,raw19CompactJob1479,raw19CompactJob1506,raw19CompactJob1533]
theorem raw19_compact_checked_20 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup20=true := by decide +kernel
#print axioms raw19_compact_checked_20
end FullTurnCertificate
