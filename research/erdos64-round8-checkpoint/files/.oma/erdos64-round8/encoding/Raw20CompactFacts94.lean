import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup94 : List (PooledRefinementJob 48) := [raw20CompactJob1560,raw20CompactJob1562,raw20CompactJob1565,raw20CompactJob1568]
theorem raw20_compact_checked_94 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup94=true := by decide +kernel
#print axioms raw20_compact_checked_94
end FullTurnCertificate
