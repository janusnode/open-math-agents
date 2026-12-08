import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup99 : List (PooledRefinementJob 48) := [raw20CompactJob1619,raw20CompactJob1622,raw20CompactJob1625,raw20CompactJob1628]
theorem raw20_compact_checked_99 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup99=true := by decide +kernel
#print axioms raw20_compact_checked_99
end FullTurnCertificate
