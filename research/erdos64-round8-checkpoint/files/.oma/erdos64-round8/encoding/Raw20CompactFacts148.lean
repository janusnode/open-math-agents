import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup148 : List (PooledRefinementJob 48) := [raw20CompactJob3557,raw20CompactJob3559,raw20CompactJob3561,raw20CompactJob3563]
theorem raw20_compact_checked_148 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup148=true := by decide +kernel
#print axioms raw20_compact_checked_148
end FullTurnCertificate
