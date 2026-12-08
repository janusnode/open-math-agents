import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup93 : List (PooledRefinementJob 48) := [raw20CompactJob1552,raw20CompactJob1554,raw20CompactJob1556,raw20CompactJob1558]
theorem raw20_compact_checked_93 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup93=true := by decide +kernel
#print axioms raw20_compact_checked_93
end FullTurnCertificate
