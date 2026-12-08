import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup17 : List (PooledRefinementJob 48) := [raw20CompactJob217,raw20CompactJob220,raw20CompactJob223,raw20CompactJob226]
theorem raw20_compact_checked_17 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup17=true := by decide +kernel
#print axioms raw20_compact_checked_17
end FullTurnCertificate
