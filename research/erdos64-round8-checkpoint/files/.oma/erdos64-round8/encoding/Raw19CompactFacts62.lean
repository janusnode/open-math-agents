import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup62 : List (PooledRefinementJob 48) := [raw19CompactJob4875,raw19CompactJob4882,raw19CompactJob4889,raw19CompactJob4896]
theorem raw19_compact_checked_62 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup62=true := by decide +kernel
#print axioms raw19_compact_checked_62
end FullTurnCertificate
