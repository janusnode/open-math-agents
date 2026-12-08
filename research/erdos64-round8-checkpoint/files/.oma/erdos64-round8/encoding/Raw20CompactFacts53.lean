import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup53 : List (PooledRefinementJob 48) := [raw20CompactJob1067,raw20CompactJob1069,raw20CompactJob1071,raw20CompactJob1073]
theorem raw20_compact_checked_53 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup53=true := by decide +kernel
#print axioms raw20_compact_checked_53
end FullTurnCertificate
