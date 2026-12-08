import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup117 : List (PooledRefinementJob 48) := [raw20CompactJob2546,raw20CompactJob2585,raw20CompactJob2624,raw20CompactJob2647]
theorem raw20_compact_checked_117 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup117=true := by decide +kernel
#print axioms raw20_compact_checked_117
end FullTurnCertificate
