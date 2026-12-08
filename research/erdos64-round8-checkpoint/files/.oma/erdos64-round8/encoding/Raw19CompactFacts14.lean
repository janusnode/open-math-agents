import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup14 : List (PooledRefinementJob 48) := [raw19CompactJob1291,raw19CompactJob1296,raw19CompactJob1304,raw19CompactJob1312]
theorem raw19_compact_checked_14 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup14=true := by decide +kernel
#print axioms raw19_compact_checked_14
end FullTurnCertificate
