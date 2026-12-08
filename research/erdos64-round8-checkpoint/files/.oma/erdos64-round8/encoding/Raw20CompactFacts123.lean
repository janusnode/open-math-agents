import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup123 : List (PooledRefinementJob 48) := [raw20CompactJob2997,raw20CompactJob3000,raw20CompactJob3003,raw20CompactJob3006]
theorem raw20_compact_checked_123 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup123=true := by decide +kernel
#print axioms raw20_compact_checked_123
end FullTurnCertificate
