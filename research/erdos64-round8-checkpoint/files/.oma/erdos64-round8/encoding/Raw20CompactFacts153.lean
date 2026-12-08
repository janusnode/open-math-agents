import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup153 : List (PooledRefinementJob 48) := [raw20CompactJob3614,raw20CompactJob3617,raw20CompactJob3620,raw20CompactJob3623]
theorem raw20_compact_checked_153 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup153=true := by decide +kernel
#print axioms raw20_compact_checked_153
end FullTurnCertificate
