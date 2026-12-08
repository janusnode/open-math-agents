import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup43 : List (PooledRefinementJob 48) := [raw19CompactJob3400,raw19CompactJob3460,raw19CompactJob3500,raw19CompactJob3524]
theorem raw19_compact_checked_43 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup43=true := by decide +kernel
#print axioms raw19_compact_checked_43
end FullTurnCertificate
