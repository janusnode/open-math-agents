import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup67 : List (PooledRefinementJob 48) := [raw19CompactJob5049,raw19CompactJob5060,raw19CompactJob5108,raw19CompactJob5156]
theorem raw19_compact_checked_67 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup67=true := by decide +kernel
#print axioms raw19_compact_checked_67
end FullTurnCertificate
