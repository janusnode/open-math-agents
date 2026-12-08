import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup13 : List (PooledRefinementJob 48) := [raw19CompactJob1259,raw19CompactJob1270,raw19CompactJob1275,raw19CompactJob1283]
theorem raw19_compact_checked_13 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup13=true := by decide +kernel
#print axioms raw19_compact_checked_13
end FullTurnCertificate
