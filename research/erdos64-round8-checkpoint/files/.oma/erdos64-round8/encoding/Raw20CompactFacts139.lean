import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup139 : List (PooledRefinementJob 48) := [raw20CompactJob3456,raw20CompactJob3458,raw20CompactJob3461,raw20CompactJob3464]
theorem raw20_compact_checked_139 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup139=true := by decide +kernel
#print axioms raw20_compact_checked_139
end FullTurnCertificate
