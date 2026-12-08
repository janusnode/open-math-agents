import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup155 : List (PooledRefinementJob 48) := [raw20CompactJob3638,raw20CompactJob3643,raw20CompactJob3646,raw20CompactJob3648]
theorem raw20_compact_checked_155 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup155=true := by decide +kernel
#print axioms raw20_compact_checked_155
end FullTurnCertificate
