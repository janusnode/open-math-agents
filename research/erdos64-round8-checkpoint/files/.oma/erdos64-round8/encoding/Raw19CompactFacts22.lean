import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup22 : List (PooledRefinementJob 48) := [raw19CompactJob1650,raw19CompactJob1665,raw19CompactJob1716,raw19CompactJob1752]
theorem raw19_compact_checked_22 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup22=true := by decide +kernel
#print axioms raw19_compact_checked_22
end FullTurnCertificate
