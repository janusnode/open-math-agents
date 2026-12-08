import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup196 : List (PooledRefinementJob 48) := [raw20CompactJob4581,raw20CompactJob4588,raw20CompactJob4602,raw20CompactJob4616]
theorem raw20_compact_checked_196 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup196=true := by decide +kernel
#print axioms raw20_compact_checked_196
end FullTurnCertificate
