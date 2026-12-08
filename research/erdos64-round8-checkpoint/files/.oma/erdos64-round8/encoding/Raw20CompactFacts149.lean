import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup149 : List (PooledRefinementJob 48) := [raw20CompactJob3566,raw20CompactJob3569,raw20CompactJob3572,raw20CompactJob3575]
theorem raw20_compact_checked_149 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup149=true := by decide +kernel
#print axioms raw20_compact_checked_149
end FullTurnCertificate
