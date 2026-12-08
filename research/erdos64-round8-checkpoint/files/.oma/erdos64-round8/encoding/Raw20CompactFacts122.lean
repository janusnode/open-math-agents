import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup122 : List (PooledRefinementJob 48) := [raw20CompactJob2989,raw20CompactJob2991,raw20CompactJob2993,raw20CompactJob2995]
theorem raw20_compact_checked_122 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup122=true := by decide +kernel
#print axioms raw20_compact_checked_122
end FullTurnCertificate
