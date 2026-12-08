import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup59 : List (PooledRefinementJob 48) := [raw19CompactJob4768,raw19CompactJob4775,raw19CompactJob4782,raw19CompactJob4806]
theorem raw19_compact_checked_59 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup59=true := by decide +kernel
#print axioms raw19_compact_checked_59
end FullTurnCertificate
