import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup32 : List (PooledRefinementJob 48) := [raw19CompactJob2421,raw19CompactJob2442,raw19CompactJob2451,raw19CompactJob2458]
theorem raw19_compact_checked_32 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup32=true := by decide +kernel
#print axioms raw19_compact_checked_32
end FullTurnCertificate
