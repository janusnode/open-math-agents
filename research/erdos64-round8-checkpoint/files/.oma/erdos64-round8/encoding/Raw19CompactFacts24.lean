import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup24 : List (PooledRefinementJob 48) := [raw19CompactJob1954,raw19CompactJob1978,raw19CompactJob2002,raw19CompactJob2042]
theorem raw19_compact_checked_24 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup24=true := by decide +kernel
#print axioms raw19_compact_checked_24
end FullTurnCertificate
