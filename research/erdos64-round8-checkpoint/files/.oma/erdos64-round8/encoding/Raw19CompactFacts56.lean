import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup56 : List (PooledRefinementJob 48) := [raw19CompactJob4643,raw19CompactJob4648,raw19CompactJob4659,raw19CompactJob4667]
theorem raw19_compact_checked_56 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup56=true := by decide +kernel
#print axioms raw19_compact_checked_56
end FullTurnCertificate
