import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup118 : List (PooledRefinementJob 48) := [raw20CompactJob2670,raw20CompactJob2687,raw20CompactJob2706,raw20CompactJob2723]
theorem raw20_compact_checked_118 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup118=true := by decide +kernel
#print axioms raw20_compact_checked_118
end FullTurnCertificate
