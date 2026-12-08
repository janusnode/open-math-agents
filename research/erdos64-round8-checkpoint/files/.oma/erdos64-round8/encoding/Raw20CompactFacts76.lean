import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup76 : List (PooledRefinementJob 48) := [raw20CompactJob1317,raw20CompactJob1320,raw20CompactJob1323,raw20CompactJob1326]
theorem raw20_compact_checked_76 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup76=true := by decide +kernel
#print axioms raw20_compact_checked_76
end FullTurnCertificate
