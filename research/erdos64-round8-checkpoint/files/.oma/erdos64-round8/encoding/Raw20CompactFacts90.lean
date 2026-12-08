import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup90 : List (PooledRefinementJob 48) := [raw20CompactJob1519,raw20CompactJob1522,raw20CompactJob1525,raw20CompactJob1528]
theorem raw20_compact_checked_90 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup90=true := by decide +kernel
#print axioms raw20_compact_checked_90
end FullTurnCertificate
