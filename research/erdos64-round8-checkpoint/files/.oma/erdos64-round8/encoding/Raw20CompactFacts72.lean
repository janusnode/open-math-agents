import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup72 : List (PooledRefinementJob 48) := [raw20CompactJob1269,raw20CompactJob1272,raw20CompactJob1275,raw20CompactJob1278]
theorem raw20_compact_checked_72 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup72=true := by decide +kernel
#print axioms raw20_compact_checked_72
end FullTurnCertificate
