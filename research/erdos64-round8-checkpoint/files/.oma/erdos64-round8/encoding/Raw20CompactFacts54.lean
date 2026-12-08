import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup54 : List (PooledRefinementJob 48) := [raw20CompactJob1075,raw20CompactJob1077,raw20CompactJob1079,raw20CompactJob1081]
theorem raw20_compact_checked_54 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup54=true := by decide +kernel
#print axioms raw20_compact_checked_54
end FullTurnCertificate
