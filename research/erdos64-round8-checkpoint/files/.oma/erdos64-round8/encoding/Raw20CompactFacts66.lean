import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup66 : List (PooledRefinementJob 48) := [raw20CompactJob1205,raw20CompactJob1208,raw20CompactJob1211,raw20CompactJob1214]
theorem raw20_compact_checked_66 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup66=true := by decide +kernel
#print axioms raw20_compact_checked_66
end FullTurnCertificate
