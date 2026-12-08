import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup54 : List (PooledRefinementJob 48) := [raw19CompactJob4579,raw19CompactJob4584,raw19CompactJob4595,raw19CompactJob4600]
theorem raw19_compact_checked_54 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup54=true := by decide +kernel
#print axioms raw19_compact_checked_54
end FullTurnCertificate
