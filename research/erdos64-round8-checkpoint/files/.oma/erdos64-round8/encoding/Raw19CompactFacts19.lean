import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup19 : List (PooledRefinementJob 48) := [raw19CompactJob1445,raw19CompactJob1453,raw19CompactJob1461,raw19CompactJob1469]
theorem raw19_compact_checked_19 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup19=true := by decide +kernel
#print axioms raw19_compact_checked_19
end FullTurnCertificate
