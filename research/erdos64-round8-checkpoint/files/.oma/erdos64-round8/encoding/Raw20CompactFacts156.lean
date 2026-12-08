import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup156 : List (PooledRefinementJob 48) := [raw20CompactJob3650,raw20CompactJob3652,raw20CompactJob3654,raw20CompactJob3656]
theorem raw20_compact_checked_156 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup156=true := by decide +kernel
#print axioms raw20_compact_checked_156
end FullTurnCertificate
