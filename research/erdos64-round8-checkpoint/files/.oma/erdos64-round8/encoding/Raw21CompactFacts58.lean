import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup58 : List (PooledRefinementJob 51) := [raw21CompactJob294,raw21CompactJob295,raw21CompactJob296,raw21CompactJob297]
theorem raw21_compact_checked_58 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup58=true := by decide +kernel
#print axioms raw21_compact_checked_58
end FullTurnCertificate
