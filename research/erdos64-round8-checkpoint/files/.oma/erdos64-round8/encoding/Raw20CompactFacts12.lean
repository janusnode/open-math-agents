import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup12 : List (PooledRefinementJob 48) := [raw20CompactJob157,raw20CompactJob160,raw20CompactJob163,raw20CompactJob166]
theorem raw20_compact_checked_12 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup12=true := by decide +kernel
#print axioms raw20_compact_checked_12
end FullTurnCertificate
