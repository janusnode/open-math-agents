import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup104 : List (PooledRefinementJob 48) := [raw20CompactJob1936,raw20CompactJob1947,raw20CompactJob1958,raw20CompactJob1970]
theorem raw20_compact_checked_104 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup104=true := by decide +kernel
#print axioms raw20_compact_checked_104
end FullTurnCertificate
