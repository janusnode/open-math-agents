import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup31 : List (PooledRefinementJob 48) := [raw19CompactJob2365,raw19CompactJob2379,raw19CompactJob2393,raw19CompactJob2407]
theorem raw19_compact_checked_31 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup31=true := by decide +kernel
#print axioms raw19_compact_checked_31
end FullTurnCertificate
