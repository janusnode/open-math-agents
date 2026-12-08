import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup168 : List (PooledRefinementJob 48) := [raw20CompactJob3968,raw20CompactJob3971,raw20CompactJob3974,raw20CompactJob3977]
theorem raw20_compact_checked_168 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup168=true := by decide +kernel
#print axioms raw20_compact_checked_168
end FullTurnCertificate
