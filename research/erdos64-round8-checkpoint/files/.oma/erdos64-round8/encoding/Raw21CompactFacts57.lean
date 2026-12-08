import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup57 : List (PooledRefinementJob 51) := [raw21CompactJob290,raw21CompactJob291,raw21CompactJob292,raw21CompactJob293]
theorem raw21_compact_checked_57 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup57=true := by decide +kernel
#print axioms raw21_compact_checked_57
end FullTurnCertificate
