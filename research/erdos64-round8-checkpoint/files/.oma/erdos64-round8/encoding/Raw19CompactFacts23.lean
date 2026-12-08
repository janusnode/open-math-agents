import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup23 : List (PooledRefinementJob 48) := [raw19CompactJob1826,raw19CompactJob1867,raw19CompactJob1888,raw19CompactJob1921]
theorem raw19_compact_checked_23 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup23=true := by decide +kernel
#print axioms raw19_compact_checked_23
end FullTurnCertificate
