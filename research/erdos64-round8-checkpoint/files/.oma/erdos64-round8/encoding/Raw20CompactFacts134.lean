import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup134 : List (PooledRefinementJob 48) := [raw20CompactJob3142,raw20CompactJob3161,raw20CompactJob3174,raw20CompactJob3223]
theorem raw20_compact_checked_134 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup134=true := by decide +kernel
#print axioms raw20_compact_checked_134
end FullTurnCertificate
