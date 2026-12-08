import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup67 : List (PooledRefinementJob 48) := [raw20CompactJob1217,raw20CompactJob1220,raw20CompactJob1223,raw20CompactJob1226]
theorem raw20_compact_checked_67 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup67=true := by decide +kernel
#print axioms raw20_compact_checked_67
end FullTurnCertificate
