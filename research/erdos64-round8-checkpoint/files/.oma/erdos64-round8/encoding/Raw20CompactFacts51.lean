import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup51 : List (PooledRefinementJob 48) := [raw20CompactJob1042,raw20CompactJob1045,raw20CompactJob1048,raw20CompactJob1051]
theorem raw20_compact_checked_51 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup51=true := by decide +kernel
#print axioms raw20_compact_checked_51
end FullTurnCertificate
