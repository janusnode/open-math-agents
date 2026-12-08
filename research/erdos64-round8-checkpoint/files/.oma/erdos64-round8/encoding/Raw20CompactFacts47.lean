import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup47 : List (PooledRefinementJob 48) := [raw20CompactJob994,raw20CompactJob997,raw20CompactJob1000,raw20CompactJob1003]
theorem raw20_compact_checked_47 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup47=true := by decide +kernel
#print axioms raw20_compact_checked_47
end FullTurnCertificate
