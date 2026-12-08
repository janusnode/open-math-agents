import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup35 : List (PooledRefinementJob 48) := [raw20CompactJob859,raw20CompactJob862,raw20CompactJob865,raw20CompactJob868]
theorem raw20_compact_checked_35 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup35=true := by decide +kernel
#print axioms raw20_compact_checked_35
end FullTurnCertificate
