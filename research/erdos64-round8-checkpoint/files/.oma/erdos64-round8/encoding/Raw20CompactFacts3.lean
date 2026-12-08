import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup3 : List (PooledRefinementJob 48) := [raw20CompactJob50,raw20CompactJob52,raw20CompactJob55,raw20CompactJob58]
theorem raw20_compact_checked_3 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup3=true := by decide +kernel
#print axioms raw20_compact_checked_3
end FullTurnCertificate
