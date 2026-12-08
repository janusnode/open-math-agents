import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup105 : List (PooledRefinementJob 48) := [raw20CompactJob1979,raw20CompactJob1988,raw20CompactJob2000,raw20CompactJob2009]
theorem raw20_compact_checked_105 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup105=true := by decide +kernel
#print axioms raw20_compact_checked_105
end FullTurnCertificate
