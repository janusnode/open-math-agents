import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup21 : List (PooledRefinementJob 48) := [raw19CompactJob1563,raw19CompactJob1590,raw19CompactJob1617,raw19CompactJob1635]
theorem raw19_compact_checked_21 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup21=true := by decide +kernel
#print axioms raw19_compact_checked_21
end FullTurnCertificate
