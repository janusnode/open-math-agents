import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup92 : List (PooledRefinementJob 48) := [raw20CompactJob1544,raw20CompactJob1546,raw20CompactJob1548,raw20CompactJob1550]
theorem raw20_compact_checked_92 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup92=true := by decide +kernel
#print axioms raw20_compact_checked_92
end FullTurnCertificate
