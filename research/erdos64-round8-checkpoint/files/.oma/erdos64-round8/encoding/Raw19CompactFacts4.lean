import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup4 : List (PooledRefinementJob 48) := [raw19CompactJob527,raw19CompactJob571,raw19CompactJob588,raw19CompactJob632]
theorem raw19_compact_checked_4 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup4=true := by decide +kernel
#print axioms raw19_compact_checked_4
end FullTurnCertificate
