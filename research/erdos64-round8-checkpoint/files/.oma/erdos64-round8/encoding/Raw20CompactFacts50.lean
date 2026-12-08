import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup50 : List (PooledRefinementJob 48) := [raw20CompactJob1030,raw20CompactJob1033,raw20CompactJob1036,raw20CompactJob1039]
theorem raw20_compact_checked_50 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup50=true := by decide +kernel
#print axioms raw20_compact_checked_50
end FullTurnCertificate
