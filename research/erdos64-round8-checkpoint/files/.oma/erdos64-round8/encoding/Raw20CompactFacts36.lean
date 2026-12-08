import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup36 : List (PooledRefinementJob 48) := [raw20CompactJob871,raw20CompactJob874,raw20CompactJob877,raw20CompactJob880]
theorem raw20_compact_checked_36 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup36=true := by decide +kernel
#print axioms raw20_compact_checked_36
end FullTurnCertificate
