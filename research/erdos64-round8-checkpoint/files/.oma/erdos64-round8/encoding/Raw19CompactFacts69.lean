import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup69 : List (PooledRefinementJob 48) := [raw19CompactJob5238,raw19CompactJob5249,raw19CompactJob5330,raw19CompactJob5355]
theorem raw19_compact_checked_69 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup69=true := by decide +kernel
#print axioms raw19_compact_checked_69
end FullTurnCertificate
