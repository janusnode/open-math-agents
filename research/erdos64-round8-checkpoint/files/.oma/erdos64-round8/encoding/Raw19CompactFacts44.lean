import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup44 : List (PooledRefinementJob 48) := [raw19CompactJob3564,raw19CompactJob3588,raw19CompactJob3618,raw19CompactJob3630]
theorem raw19_compact_checked_44 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup44=true := by decide +kernel
#print axioms raw19_compact_checked_44
end FullTurnCertificate
