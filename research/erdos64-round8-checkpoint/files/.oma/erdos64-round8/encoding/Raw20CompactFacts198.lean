import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup198 : List (PooledRefinementJob 48) := [raw20CompactJob4776]
theorem raw20_compact_checked_198 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup198=true := by decide +kernel
#print axioms raw20_compact_checked_198
end FullTurnCertificate
