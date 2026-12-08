import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup40 : List (PooledRefinementJob 48) := [raw19CompactJob2898,raw19CompactJob2910,raw19CompactJob2922,raw19CompactJob3003]
theorem raw19_compact_checked_40 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup40=true := by decide +kernel
#print axioms raw19_compact_checked_40
end FullTurnCertificate
