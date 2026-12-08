import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup135 : List (PooledRefinementJob 48) := [raw20CompactJob3272,raw20CompactJob3321,raw20CompactJob3355,raw20CompactJob3389]
theorem raw20_compact_checked_135 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup135=true := by decide +kernel
#print axioms raw20_compact_checked_135
end FullTurnCertificate
