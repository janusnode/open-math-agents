import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup15 : List (PooledRefinementJob 48) := [raw19CompactJob1317,raw19CompactJob1328,raw19CompactJob1333,raw19CompactJob1338]
theorem raw19_compact_checked_15 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup15=true := by decide +kernel
#print axioms raw19_compact_checked_15
end FullTurnCertificate
