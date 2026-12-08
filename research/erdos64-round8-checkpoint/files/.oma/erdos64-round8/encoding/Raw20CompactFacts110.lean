import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup110 : List (PooledRefinementJob 48) := [raw20CompactJob2211,raw20CompactJob2223,raw20CompactJob2232,raw20CompactJob2241]
theorem raw20_compact_checked_110 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup110=true := by decide +kernel
#print axioms raw20_compact_checked_110
end FullTurnCertificate
