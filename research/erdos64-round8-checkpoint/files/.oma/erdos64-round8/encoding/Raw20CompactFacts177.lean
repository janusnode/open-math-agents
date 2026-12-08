import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup177 : List (PooledRefinementJob 48) := [raw20CompactJob4078,raw20CompactJob4080,raw20CompactJob4082,raw20CompactJob4084]
theorem raw20_compact_checked_177 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup177=true := by decide +kernel
#print axioms raw20_compact_checked_177
end FullTurnCertificate
