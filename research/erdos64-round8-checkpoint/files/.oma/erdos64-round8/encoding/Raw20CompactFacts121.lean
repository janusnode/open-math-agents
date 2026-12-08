import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup121 : List (PooledRefinementJob 48) := [raw20CompactJob2981,raw20CompactJob2983,raw20CompactJob2985,raw20CompactJob2987]
theorem raw20_compact_checked_121 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup121=true := by decide +kernel
#print axioms raw20_compact_checked_121
end FullTurnCertificate
