import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup39 : List (PooledRefinementJob 48) := [raw20CompactJob907,raw20CompactJob910,raw20CompactJob913,raw20CompactJob916]
theorem raw20_compact_checked_39 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup39=true := by decide +kernel
#print axioms raw20_compact_checked_39
end FullTurnCertificate
