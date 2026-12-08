import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup13 : List (PooledRefinementJob 48) := [raw20CompactJob169,raw20CompactJob172,raw20CompactJob175,raw20CompactJob178]
theorem raw20_compact_checked_13 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup13=true := by decide +kernel
#print axioms raw20_compact_checked_13
end FullTurnCertificate
