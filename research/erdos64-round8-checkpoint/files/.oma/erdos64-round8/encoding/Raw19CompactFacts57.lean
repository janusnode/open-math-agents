import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup57 : List (PooledRefinementJob 48) := [raw19CompactJob4693,raw19CompactJob4711,raw19CompactJob4719,raw19CompactJob4727]
theorem raw19_compact_checked_57 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup57=true := by decide +kernel
#print axioms raw19_compact_checked_57
end FullTurnCertificate
