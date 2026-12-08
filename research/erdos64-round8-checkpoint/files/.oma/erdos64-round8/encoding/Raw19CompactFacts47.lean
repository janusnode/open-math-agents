import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup47 : List (PooledRefinementJob 48) := [raw19CompactJob3923,raw19CompactJob3967,raw19CompactJob3984,raw19CompactJob4028]
theorem raw19_compact_checked_47 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup47=true := by decide +kernel
#print axioms raw19_compact_checked_47
end FullTurnCertificate
