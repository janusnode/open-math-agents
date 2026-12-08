import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup40 : List (PooledRefinementJob 51) := [raw21CompactJob182,raw21CompactJob183,raw21CompactJob184,raw21CompactJob185]
theorem raw21_compact_checked_40 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup40=true := by decide +kernel
#print axioms raw21_compact_checked_40
end FullTurnCertificate
