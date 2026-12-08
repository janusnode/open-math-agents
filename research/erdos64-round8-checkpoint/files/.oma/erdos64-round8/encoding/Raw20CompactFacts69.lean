import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup69 : List (PooledRefinementJob 48) := [raw20CompactJob1241,raw20CompactJob1246,raw20CompactJob1249,raw20CompactJob1251]
theorem raw20_compact_checked_69 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup69=true := by decide +kernel
#print axioms raw20_compact_checked_69
end FullTurnCertificate
