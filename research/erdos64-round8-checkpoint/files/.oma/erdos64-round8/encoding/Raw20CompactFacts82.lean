import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup82 : List (PooledRefinementJob 48) := [raw20CompactJob1423,raw20CompactJob1426,raw20CompactJob1429,raw20CompactJob1432]
theorem raw20_compact_checked_82 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup82=true := by decide +kernel
#print axioms raw20_compact_checked_82
end FullTurnCertificate
