import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup162 : List (PooledRefinementJob 48) := [raw20CompactJob3713,raw20CompactJob3716,raw20CompactJob3719,raw20CompactJob3722]
theorem raw20_compact_checked_162 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup162=true := by decide +kernel
#print axioms raw20_compact_checked_162
end FullTurnCertificate
