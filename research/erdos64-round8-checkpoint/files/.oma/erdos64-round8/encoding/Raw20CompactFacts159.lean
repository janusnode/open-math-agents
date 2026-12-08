import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup159 : List (PooledRefinementJob 48) := [raw20CompactJob3677,raw20CompactJob3680,raw20CompactJob3683,raw20CompactJob3686]
theorem raw20_compact_checked_159 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup159=true := by decide +kernel
#print axioms raw20_compact_checked_159
end FullTurnCertificate
