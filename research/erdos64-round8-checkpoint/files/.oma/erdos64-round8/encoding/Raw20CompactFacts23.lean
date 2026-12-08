import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup23 : List (PooledRefinementJob 48) := [raw20CompactJob299,raw20CompactJob344,raw20CompactJob347,raw20CompactJob349]
theorem raw20_compact_checked_23 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup23=true := by decide +kernel
#print axioms raw20_compact_checked_23
end FullTurnCertificate
