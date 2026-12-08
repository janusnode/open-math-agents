import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup66 : List (PooledRefinementJob 48) := [raw19CompactJob5017,raw19CompactJob5024,raw19CompactJob5031,raw19CompactJob5038]
theorem raw19_compact_checked_66 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup66=true := by decide +kernel
#print axioms raw19_compact_checked_66
end FullTurnCertificate
