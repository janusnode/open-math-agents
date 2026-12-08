import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup38 : List (PooledRefinementJob 48) := [raw19CompactJob2792,raw19CompactJob2812,raw19CompactJob2819,raw19CompactJob2826]
theorem raw19_compact_checked_38 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup38=true := by decide +kernel
#print axioms raw19_compact_checked_38
end FullTurnCertificate
