import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup10 : List (PooledRefinementJob 48) := [raw19CompactJob1115,raw19CompactJob1120,raw19CompactJob1149,raw19CompactJob1157]
theorem raw19_compact_checked_10 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup10=true := by decide +kernel
#print axioms raw19_compact_checked_10
end FullTurnCertificate
