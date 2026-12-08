import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup102 : List (PooledRefinementJob 48) := [raw20CompactJob1798,raw20CompactJob1807,raw20CompactJob1816,raw20CompactJob1834]
theorem raw20_compact_checked_102 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup102=true := by decide +kernel
#print axioms raw20_compact_checked_102
end FullTurnCertificate
