import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup25 : List (PooledRefinementJob 48) := [raw20CompactJob361,raw20CompactJob364,raw20CompactJob367,raw20CompactJob370]
theorem raw20_compact_checked_25 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup25=true := by decide +kernel
#print axioms raw20_compact_checked_25
end FullTurnCertificate
