import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup103 : List (PooledRefinementJob 48) := [raw20CompactJob1846,raw20CompactJob1876,raw20CompactJob1900,raw20CompactJob1918]
theorem raw20_compact_checked_103 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup103=true := by decide +kernel
#print axioms raw20_compact_checked_103
end FullTurnCertificate
