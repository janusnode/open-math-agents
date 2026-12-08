import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup87 : List (PooledRefinementJob 48) := [raw20CompactJob1483,raw20CompactJob1486,raw20CompactJob1489,raw20CompactJob1492]
theorem raw20_compact_checked_87 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup87=true := by decide +kernel
#print axioms raw20_compact_checked_87
end FullTurnCertificate
