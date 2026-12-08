import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup7 : List (PooledRefinementJob 48) := [raw20CompactJob97,raw20CompactJob100,raw20CompactJob103,raw20CompactJob106]
theorem raw20_compact_checked_7 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup7=true := by decide +kernel
#print axioms raw20_compact_checked_7
end FullTurnCertificate
