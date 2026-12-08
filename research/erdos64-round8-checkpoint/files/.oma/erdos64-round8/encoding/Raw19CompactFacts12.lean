import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup12 : List (PooledRefinementJob 48) := [raw19CompactJob1233,raw19CompactJob1241,raw19CompactJob1246,raw19CompactJob1254]
theorem raw19_compact_checked_12 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup12=true := by decide +kernel
#print axioms raw19_compact_checked_12
end FullTurnCertificate
