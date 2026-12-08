import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup61 : List (PooledRefinementJob 48) := [raw20CompactJob1153,raw20CompactJob1156,raw20CompactJob1159,raw20CompactJob1164]
theorem raw20_compact_checked_61 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup61=true := by decide +kernel
#print axioms raw20_compact_checked_61
end FullTurnCertificate
