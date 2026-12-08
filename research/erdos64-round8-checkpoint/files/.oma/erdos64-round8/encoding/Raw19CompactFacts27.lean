import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup27 : List (PooledRefinementJob 48) := [raw19CompactJob2176,raw19CompactJob2185,raw19CompactJob2194,raw19CompactJob2222]
theorem raw19_compact_checked_27 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup27=true := by decide +kernel
#print axioms raw19_compact_checked_27
end FullTurnCertificate
