import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup100 : List (PooledRefinementJob 48) := [raw20CompactJob1630,raw20CompactJob1653,raw20CompactJob1676,raw20CompactJob1711]
theorem raw20_compact_checked_100 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup100=true := by decide +kernel
#print axioms raw20_compact_checked_100
end FullTurnCertificate
