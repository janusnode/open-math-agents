import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup29 : List (PooledRefinementJob 48) := [raw20CompactJob409,raw20CompactJob412,raw20CompactJob415,raw20CompactJob418]
theorem raw20_compact_checked_29 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup29=true := by decide +kernel
#print axioms raw20_compact_checked_29
end FullTurnCertificate
