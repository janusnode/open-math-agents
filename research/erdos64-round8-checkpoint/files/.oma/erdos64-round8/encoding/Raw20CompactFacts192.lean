import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup192 : List (PooledRefinementJob 48) := [raw20CompactJob4448,raw20CompactJob4455,raw20CompactJob4462,raw20CompactJob4471]
theorem raw20_compact_checked_192 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup192=true := by decide +kernel
#print axioms raw20_compact_checked_192
end FullTurnCertificate
