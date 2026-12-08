import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup85 : List (PooledRefinementJob 48) := [raw20CompactJob1459,raw20CompactJob1462,raw20CompactJob1465,raw20CompactJob1468]
theorem raw20_compact_checked_85 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup85=true := by decide +kernel
#print axioms raw20_compact_checked_85
end FullTurnCertificate
