import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup165 : List (PooledRefinementJob 48) := [raw20CompactJob3942,raw20CompactJob3944,raw20CompactJob3946,raw20CompactJob3948]
theorem raw20_compact_checked_165 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup165=true := by decide +kernel
#print axioms raw20_compact_checked_165
end FullTurnCertificate
