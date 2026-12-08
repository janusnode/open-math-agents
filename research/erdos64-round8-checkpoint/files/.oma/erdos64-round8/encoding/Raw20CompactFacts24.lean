import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup24 : List (PooledRefinementJob 48) := [raw20CompactJob351,raw20CompactJob353,raw20CompactJob355,raw20CompactJob358]
theorem raw20_compact_checked_24 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup24=true := by decide +kernel
#print axioms raw20_compact_checked_24
end FullTurnCertificate
