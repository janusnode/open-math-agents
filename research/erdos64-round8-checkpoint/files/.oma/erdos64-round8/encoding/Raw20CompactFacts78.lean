import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup78 : List (PooledRefinementJob 48) := [raw20CompactJob1384,raw20CompactJob1386,raw20CompactJob1388,raw20CompactJob1390]
theorem raw20_compact_checked_78 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup78=true := by decide +kernel
#print axioms raw20_compact_checked_78
end FullTurnCertificate
