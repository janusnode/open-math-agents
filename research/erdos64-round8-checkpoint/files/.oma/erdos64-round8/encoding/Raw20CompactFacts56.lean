import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup56 : List (PooledRefinementJob 48) := [raw20CompactJob1093,raw20CompactJob1096,raw20CompactJob1099,raw20CompactJob1102]
theorem raw20_compact_checked_56 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup56=true := by decide +kernel
#print axioms raw20_compact_checked_56
end FullTurnCertificate
