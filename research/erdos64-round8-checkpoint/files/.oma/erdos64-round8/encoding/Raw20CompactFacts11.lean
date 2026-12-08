import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup11 : List (PooledRefinementJob 48) := [raw20CompactJob145,raw20CompactJob148,raw20CompactJob151,raw20CompactJob154]
theorem raw20_compact_checked_11 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup11=true := by decide +kernel
#print axioms raw20_compact_checked_11
end FullTurnCertificate
