import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup175 : List (PooledRefinementJob 48) := [raw20CompactJob4052,raw20CompactJob4055,raw20CompactJob4058,raw20CompactJob4061]
theorem raw20_compact_checked_175 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup175=true := by decide +kernel
#print axioms raw20_compact_checked_175
end FullTurnCertificate
