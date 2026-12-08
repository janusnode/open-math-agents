import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup75 : List (PooledRefinementJob 48) := [raw20CompactJob1305,raw20CompactJob1308,raw20CompactJob1311,raw20CompactJob1314]
theorem raw20_compact_checked_75 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup75=true := by decide +kernel
#print axioms raw20_compact_checked_75
end FullTurnCertificate
