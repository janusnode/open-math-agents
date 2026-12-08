import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup52 : List (PooledRefinementJob 48) := [raw19CompactJob4431,raw19CompactJob4457,raw19CompactJob4474,raw19CompactJob4503]
theorem raw19_compact_checked_52 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup52=true := by decide +kernel
#print axioms raw19_compact_checked_52
end FullTurnCertificate
