import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup188 : List (PooledRefinementJob 48) := [raw20CompactJob4314,raw20CompactJob4326,raw20CompactJob4333,raw20CompactJob4340]
theorem raw20_compact_checked_188 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup188=true := by decide +kernel
#print axioms raw20_compact_checked_188
end FullTurnCertificate
