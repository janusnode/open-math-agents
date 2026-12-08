import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup83 : List (PooledRefinementJob 48) := [raw20CompactJob1435,raw20CompactJob1438,raw20CompactJob1441,raw20CompactJob1444]
theorem raw20_compact_checked_83 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup83=true := by decide +kernel
#print axioms raw20_compact_checked_83
end FullTurnCertificate
