import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup39 : List (PooledRefinementJob 48) := [raw19CompactJob2833,raw19CompactJob2847,raw19CompactJob2858,raw19CompactJob2878]
theorem raw19_compact_checked_39 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup39=true := by decide +kernel
#print axioms raw19_compact_checked_39
end FullTurnCertificate
