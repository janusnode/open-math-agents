import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup16 : List (PooledRefinementJob 48) := [raw19CompactJob1346,raw19CompactJob1351,raw19CompactJob1359,raw19CompactJob1364]
theorem raw19_compact_checked_16 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup16=true := by decide +kernel
#print axioms raw19_compact_checked_16
end FullTurnCertificate
