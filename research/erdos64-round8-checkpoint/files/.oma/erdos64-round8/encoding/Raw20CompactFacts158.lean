import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup158 : List (PooledRefinementJob 48) := [raw20CompactJob3666,raw20CompactJob3668,raw20CompactJob3671,raw20CompactJob3674]
theorem raw20_compact_checked_158 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup158=true := by decide +kernel
#print axioms raw20_compact_checked_158
end FullTurnCertificate
