import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup98 : List (PooledRefinementJob 48) := [raw20CompactJob1607,raw20CompactJob1610,raw20CompactJob1613,raw20CompactJob1616]
theorem raw20_compact_checked_98 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup98=true := by decide +kernel
#print axioms raw20_compact_checked_98
end FullTurnCertificate
