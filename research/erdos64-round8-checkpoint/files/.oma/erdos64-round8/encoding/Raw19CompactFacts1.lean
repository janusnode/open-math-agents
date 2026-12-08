import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup1 : List (PooledRefinementJob 48) := [raw19CompactJob168,raw19CompactJob192,raw19CompactJob222,raw19CompactJob234]
theorem raw19_compact_checked_1 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup1=true := by decide +kernel
#print axioms raw19_compact_checked_1
end FullTurnCertificate
