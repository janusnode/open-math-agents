import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup113 : List (PooledRefinementJob 48) := [raw20CompactJob2335,raw20CompactJob2346,raw20CompactJob2357,raw20CompactJob2369]
theorem raw20_compact_checked_113 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup113=true := by decide +kernel
#print axioms raw20_compact_checked_113
end FullTurnCertificate
