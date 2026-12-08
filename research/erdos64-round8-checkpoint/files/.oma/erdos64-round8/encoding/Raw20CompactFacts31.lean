import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup31 : List (PooledRefinementJob 48) := [raw20CompactJob665,raw20CompactJob705,raw20CompactJob763,raw20CompactJob805]
theorem raw20_compact_checked_31 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup31=true := by decide +kernel
#print axioms raw20_compact_checked_31
end FullTurnCertificate
