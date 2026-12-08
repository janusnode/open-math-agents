import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup170 : List (PooledRefinementJob 48) := [raw20CompactJob3992,raw20CompactJob3995,raw20CompactJob3998,raw20CompactJob4001]
theorem raw20_compact_checked_170 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup170=true := by decide +kernel
#print axioms raw20_compact_checked_170
end FullTurnCertificate
