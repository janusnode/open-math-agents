import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup51 : List (PooledRefinementJob 48) := [raw19CompactJob4360,raw19CompactJob4389,raw19CompactJob4397,raw19CompactJob4423]
theorem raw19_compact_checked_51 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup51=true := by decide +kernel
#print axioms raw19_compact_checked_51
end FullTurnCertificate
