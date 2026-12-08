import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup58 : List (PooledRefinementJob 48) := [raw19CompactJob4734,raw19CompactJob4741,raw19CompactJob4751,raw19CompactJob4761]
theorem raw19_compact_checked_58 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup58=true := by decide +kernel
#print axioms raw19_compact_checked_58
end FullTurnCertificate
