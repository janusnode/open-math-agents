import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup137 : List (PooledRefinementJob 48) := [raw20CompactJob3440,raw20CompactJob3442,raw20CompactJob3444,raw20CompactJob3446]
theorem raw20_compact_checked_137 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup137=true := by decide +kernel
#print axioms raw20_compact_checked_137
end FullTurnCertificate
