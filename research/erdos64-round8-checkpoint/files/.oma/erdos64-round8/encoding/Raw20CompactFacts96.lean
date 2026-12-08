import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup96 : List (PooledRefinementJob 48) := [raw20CompactJob1583,raw20CompactJob1586,raw20CompactJob1589,raw20CompactJob1592]
theorem raw20_compact_checked_96 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup96=true := by decide +kernel
#print axioms raw20_compact_checked_96
end FullTurnCertificate
