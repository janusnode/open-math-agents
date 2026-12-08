import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup109 : List (PooledRefinementJob 48) := [raw20CompactJob2165,raw20CompactJob2177,raw20CompactJob2189,raw20CompactJob2200]
theorem raw20_compact_checked_109 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup109=true := by decide +kernel
#print axioms raw20_compact_checked_109
end FullTurnCertificate
