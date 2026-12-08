import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup0 : List (PooledRefinementJob 48) := [raw19CompactJob4,raw19CompactJob64,raw19CompactJob104,raw19CompactJob128]
theorem raw19_compact_checked_0 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup0=true := by decide +kernel
#print axioms raw19_compact_checked_0
end FullTurnCertificate
