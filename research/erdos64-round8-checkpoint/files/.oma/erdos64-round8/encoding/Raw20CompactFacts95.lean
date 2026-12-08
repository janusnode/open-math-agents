import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup95 : List (PooledRefinementJob 48) := [raw20CompactJob1571,raw20CompactJob1574,raw20CompactJob1577,raw20CompactJob1580]
theorem raw20_compact_checked_95 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup95=true := by decide +kernel
#print axioms raw20_compact_checked_95
end FullTurnCertificate
