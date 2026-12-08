import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup5 : List (PooledRefinementJob 48) := [raw19CompactJob649,raw19CompactJob684,raw19CompactJob698,raw19CompactJob748]
theorem raw19_compact_checked_5 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup5=true := by decide +kernel
#print axioms raw19_compact_checked_5
end FullTurnCertificate
