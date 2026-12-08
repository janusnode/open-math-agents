import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup80 : List (PooledRefinementJob 51) := [raw21CompactJob1974,raw21CompactJob1999,raw21CompactJob2038,raw21CompactJob2075]
theorem raw21_compact_checked_80 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup80=true := by decide +kernel
#print axioms raw21_compact_checked_80
end FullTurnCertificate
