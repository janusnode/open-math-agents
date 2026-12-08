import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup17 : List (PooledRefinementJob 48) := [raw19CompactJob1372,raw19CompactJob1380,raw19CompactJob1388,raw19CompactJob1396]
theorem raw19_compact_checked_17 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup17=true := by decide +kernel
#print axioms raw19_compact_checked_17
end FullTurnCertificate
