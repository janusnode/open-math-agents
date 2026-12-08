import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup144 : List (PooledRefinementJob 48) := [raw20CompactJob3515,raw20CompactJob3518,raw20CompactJob3521,raw20CompactJob3524]
theorem raw20_compact_checked_144 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup144=true := by decide +kernel
#print axioms raw20_compact_checked_144
end FullTurnCertificate
