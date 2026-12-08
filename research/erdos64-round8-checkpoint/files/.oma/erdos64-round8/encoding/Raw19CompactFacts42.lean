import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup42 : List (PooledRefinementJob 48) := [raw19CompactJob3184,raw19CompactJob3215,raw19CompactJob3246,raw19CompactJob3353]
theorem raw19_compact_checked_42 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup42=true := by decide +kernel
#print axioms raw19_compact_checked_42
end FullTurnCertificate
