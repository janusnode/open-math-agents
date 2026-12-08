import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup60 : List (PooledRefinementJob 48) := [raw19CompactJob4813,raw19CompactJob4820,raw19CompactJob4827,raw19CompactJob4834]
theorem raw19_compact_checked_60 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup60=true := by decide +kernel
#print axioms raw19_compact_checked_60
end FullTurnCertificate
