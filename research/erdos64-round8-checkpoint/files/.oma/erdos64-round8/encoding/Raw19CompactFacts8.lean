import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup8 : List (PooledRefinementJob 48) := [raw19CompactJob976,raw19CompactJob1005,raw19CompactJob1013,raw19CompactJob1030]
theorem raw19_compact_checked_8 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup8=true := by decide +kernel
#print axioms raw19_compact_checked_8
end FullTurnCertificate
