import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup48 : List (PooledRefinementJob 48) := [raw19CompactJob4063,raw19CompactJob4077,raw19CompactJob4127,raw19CompactJob4153]
theorem raw19_compact_checked_48 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup48=true := by decide +kernel
#print axioms raw19_compact_checked_48
end FullTurnCertificate
