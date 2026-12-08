import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup115 : List (PooledRefinementJob 48) := [raw20CompactJob2435,raw20CompactJob2444,raw20CompactJob2453,raw20CompactJob2462]
theorem raw20_compact_checked_115 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup115=true := by decide +kernel
#print axioms raw20_compact_checked_115
end FullTurnCertificate
