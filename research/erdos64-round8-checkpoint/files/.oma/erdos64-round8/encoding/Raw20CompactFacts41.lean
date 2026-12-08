import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup41 : List (PooledRefinementJob 48) := [raw20CompactJob931,raw20CompactJob934,raw20CompactJob937,raw20CompactJob940]
theorem raw20_compact_checked_41 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup41=true := by decide +kernel
#print axioms raw20_compact_checked_41
end FullTurnCertificate
