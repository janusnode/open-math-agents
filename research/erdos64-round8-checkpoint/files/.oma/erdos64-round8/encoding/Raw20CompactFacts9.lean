import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup9 : List (PooledRefinementJob 48) := [raw20CompactJob121,raw20CompactJob124,raw20CompactJob127,raw20CompactJob130]
theorem raw20_compact_checked_9 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup9=true := by decide +kernel
#print axioms raw20_compact_checked_9
end FullTurnCertificate
