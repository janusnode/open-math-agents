import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup84 : List (PooledRefinementJob 48) := [raw20CompactJob1447,raw20CompactJob1450,raw20CompactJob1453,raw20CompactJob1456]
theorem raw20_compact_checked_84 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup84=true := by decide +kernel
#print axioms raw20_compact_checked_84
end FullTurnCertificate
