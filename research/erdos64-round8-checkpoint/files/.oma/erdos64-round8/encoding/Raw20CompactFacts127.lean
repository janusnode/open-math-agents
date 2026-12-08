import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup127 : List (PooledRefinementJob 48) := [raw20CompactJob3045,raw20CompactJob3048,raw20CompactJob3051,raw20CompactJob3054]
theorem raw20_compact_checked_127 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup127=true := by decide +kernel
#print axioms raw20_compact_checked_127
end FullTurnCertificate
