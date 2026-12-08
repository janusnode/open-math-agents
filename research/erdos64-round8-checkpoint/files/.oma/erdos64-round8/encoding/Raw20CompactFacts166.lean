import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup166 : List (PooledRefinementJob 48) := [raw20CompactJob3950,raw20CompactJob3952,raw20CompactJob3954,raw20CompactJob3956]
theorem raw20_compact_checked_166 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup166=true := by decide +kernel
#print axioms raw20_compact_checked_166
end FullTurnCertificate
