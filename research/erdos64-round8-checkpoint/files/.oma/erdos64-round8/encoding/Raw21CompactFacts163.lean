import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup163 : List (PooledRefinementJob 51) := [raw21CompactJob4547,raw21CompactJob4548,raw21CompactJob4549,raw21CompactJob4550]
theorem raw21_compact_checked_163 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup163=true := by decide +kernel
#print axioms raw21_compact_checked_163
end FullTurnCertificate
