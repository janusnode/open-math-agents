import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup147 : List (PooledRefinementJob 48) := [raw20CompactJob3549,raw20CompactJob3551,raw20CompactJob3553,raw20CompactJob3555]
theorem raw20_compact_checked_147 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup147=true := by decide +kernel
#print axioms raw20_compact_checked_147
end FullTurnCertificate
