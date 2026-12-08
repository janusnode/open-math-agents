import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup45 : List (PooledRefinementJob 51) := [raw21CompactJob202,raw21CompactJob203,raw21CompactJob204,raw21CompactJob205]
theorem raw21_compact_checked_45 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup45=true := by decide +kernel
#print axioms raw21_compact_checked_45
end FullTurnCertificate
