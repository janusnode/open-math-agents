import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup97 : List (PooledRefinementJob 48) := [raw20CompactJob1595,raw20CompactJob1598,raw20CompactJob1601,raw20CompactJob1604]
theorem raw20_compact_checked_97 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup97=true := by decide +kernel
#print axioms raw20_compact_checked_97
end FullTurnCertificate
