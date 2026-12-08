import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup46 : List (PooledRefinementJob 48) := [raw20CompactJob982,raw20CompactJob985,raw20CompactJob988,raw20CompactJob991]
theorem raw20_compact_checked_46 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup46=true := by decide +kernel
#print axioms raw20_compact_checked_46
end FullTurnCertificate
