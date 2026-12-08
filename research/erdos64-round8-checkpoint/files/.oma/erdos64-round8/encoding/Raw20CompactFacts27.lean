import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup27 : List (PooledRefinementJob 48) := [raw20CompactJob385,raw20CompactJob388,raw20CompactJob391,raw20CompactJob394]
theorem raw20_compact_checked_27 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup27=true := by decide +kernel
#print axioms raw20_compact_checked_27
end FullTurnCertificate
