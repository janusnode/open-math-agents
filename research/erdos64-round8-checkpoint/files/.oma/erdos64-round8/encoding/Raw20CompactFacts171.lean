import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup171 : List (PooledRefinementJob 48) := [raw20CompactJob4004,raw20CompactJob4007,raw20CompactJob4010,raw20CompactJob4013]
theorem raw20_compact_checked_171 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup171=true := by decide +kernel
#print axioms raw20_compact_checked_171
end FullTurnCertificate
