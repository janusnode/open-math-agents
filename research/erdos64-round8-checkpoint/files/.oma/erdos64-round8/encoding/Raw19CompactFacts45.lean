import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup45 : List (PooledRefinementJob 48) := [raw19CompactJob3670,raw19CompactJob3700,raw19CompactJob3724,raw19CompactJob3764]
theorem raw19_compact_checked_45 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup45=true := by decide +kernel
#print axioms raw19_compact_checked_45
end FullTurnCertificate
