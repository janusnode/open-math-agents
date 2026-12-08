import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup6 : List (PooledRefinementJob 48) := [raw20CompactJob85,raw20CompactJob88,raw20CompactJob91,raw20CompactJob94]
theorem raw20_compact_checked_6 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup6=true := by decide +kernel
#print axioms raw20_compact_checked_6
end FullTurnCertificate
