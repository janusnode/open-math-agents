import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup2 : List (PooledRefinementJob 48) := [raw20CompactJob42,raw20CompactJob44,raw20CompactJob46,raw20CompactJob48]
theorem raw20_compact_checked_2 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup2=true := by decide +kernel
#print axioms raw20_compact_checked_2
end FullTurnCertificate
