import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup183 : List (PooledRefinementJob 51) := [raw21CompactJob5919,raw21CompactJob5929,raw21CompactJob5942,raw21CompactJob5958]
theorem raw21_compact_checked_183 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup183=true := by decide +kernel
#print axioms raw21_compact_checked_183
end FullTurnCertificate
