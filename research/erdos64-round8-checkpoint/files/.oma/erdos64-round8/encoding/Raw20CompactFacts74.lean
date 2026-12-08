import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup74 : List (PooledRefinementJob 48) := [raw20CompactJob1293,raw20CompactJob1296,raw20CompactJob1299,raw20CompactJob1302]
theorem raw20_compact_checked_74 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup74=true := by decide +kernel
#print axioms raw20_compact_checked_74
end FullTurnCertificate
