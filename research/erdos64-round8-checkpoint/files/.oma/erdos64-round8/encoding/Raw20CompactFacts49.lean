import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup49 : List (PooledRefinementJob 48) := [raw20CompactJob1018,raw20CompactJob1021,raw20CompactJob1024,raw20CompactJob1027]
theorem raw20_compact_checked_49 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup49=true := by decide +kernel
#print axioms raw20_compact_checked_49
end FullTurnCertificate
