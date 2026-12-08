import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup74 : List (PooledRefinementJob 51) := [raw21CompactJob1215,raw21CompactJob1243,raw21CompactJob1269,raw21CompactJob1294]
theorem raw21_compact_checked_74 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup74=true := by decide +kernel
#print axioms raw21_compact_checked_74
end FullTurnCertificate
