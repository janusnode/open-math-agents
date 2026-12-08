import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup136 : List (PooledRefinementJob 48) := [raw20CompactJob3410,raw20CompactJob3433,raw20CompactJob3436,raw20CompactJob3438]
theorem raw20_compact_checked_136 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup136=true := by decide +kernel
#print axioms raw20_compact_checked_136
end FullTurnCertificate
