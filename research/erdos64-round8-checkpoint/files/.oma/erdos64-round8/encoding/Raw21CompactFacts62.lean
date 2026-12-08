import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup62 : List (PooledRefinementJob 51) := [raw21CompactJob310,raw21CompactJob311,raw21CompactJob312,raw21CompactJob313]
theorem raw21_compact_checked_62 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup62=true := by decide +kernel
#print axioms raw21_compact_checked_62
end FullTurnCertificate
