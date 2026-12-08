import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup73 : List (PooledRefinementJob 48) := [raw20CompactJob1281,raw20CompactJob1284,raw20CompactJob1287,raw20CompactJob1290]
theorem raw20_compact_checked_73 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup73=true := by decide +kernel
#print axioms raw20_compact_checked_73
end FullTurnCertificate
