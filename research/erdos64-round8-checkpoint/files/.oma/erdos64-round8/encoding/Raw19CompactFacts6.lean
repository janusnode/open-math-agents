import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup6 : List (PooledRefinementJob 48) := [raw19CompactJob774,raw19CompactJob791,raw19CompactJob835,raw19CompactJob864]
theorem raw19_compact_checked_6 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup6=true := by decide +kernel
#print axioms raw19_compact_checked_6
end FullTurnCertificate
