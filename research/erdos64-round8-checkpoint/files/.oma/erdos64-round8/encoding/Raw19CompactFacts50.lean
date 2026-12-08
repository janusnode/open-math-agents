import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup50 : List (PooledRefinementJob 48) := [raw19CompactJob4304,raw19CompactJob4330,raw19CompactJob4341,raw19CompactJob4355]
theorem raw19_compact_checked_50 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup50=true := by decide +kernel
#print axioms raw19_compact_checked_50
end FullTurnCertificate
