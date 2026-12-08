import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup182 : List (PooledRefinementJob 48) := [raw20CompactJob4128,raw20CompactJob4131,raw20CompactJob4134,raw20CompactJob4137]
theorem raw20_compact_checked_182 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup182=true := by decide +kernel
#print axioms raw20_compact_checked_182
end FullTurnCertificate
