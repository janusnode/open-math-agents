import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup68 : List (PooledRefinementJob 48) := [raw19CompactJob5180,raw19CompactJob5200,raw19CompactJob5220,raw19CompactJob5227]
theorem raw19_compact_checked_68 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup68=true := by decide +kernel
#print axioms raw19_compact_checked_68
end FullTurnCertificate
