import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup81 : List (PooledRefinementJob 48) := [raw20CompactJob1411,raw20CompactJob1414,raw20CompactJob1417,raw20CompactJob1420]
theorem raw20_compact_checked_81 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup81=true := by decide +kernel
#print axioms raw20_compact_checked_81
end FullTurnCertificate
