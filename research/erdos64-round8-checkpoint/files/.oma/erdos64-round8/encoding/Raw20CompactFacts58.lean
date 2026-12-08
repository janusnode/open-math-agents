import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup58 : List (PooledRefinementJob 48) := [raw20CompactJob1117,raw20CompactJob1120,raw20CompactJob1123,raw20CompactJob1126]
theorem raw20_compact_checked_58 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup58=true := by decide +kernel
#print axioms raw20_compact_checked_58
end FullTurnCertificate
