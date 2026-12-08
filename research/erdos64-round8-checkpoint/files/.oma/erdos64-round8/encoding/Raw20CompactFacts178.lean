import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup178 : List (PooledRefinementJob 48) := [raw20CompactJob4086,raw20CompactJob4088,raw20CompactJob4090,raw20CompactJob4092]
theorem raw20_compact_checked_178 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup178=true := by decide +kernel
#print axioms raw20_compact_checked_178
end FullTurnCertificate
