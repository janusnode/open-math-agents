import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup190 : List (PooledRefinementJob 48) := [raw20CompactJob4382,raw20CompactJob4389,raw20CompactJob4396,raw20CompactJob4403]
theorem raw20_compact_checked_190 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup190=true := by decide +kernel
#print axioms raw20_compact_checked_190
end FullTurnCertificate
