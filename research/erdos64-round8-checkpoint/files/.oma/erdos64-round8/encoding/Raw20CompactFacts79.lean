import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup79 : List (PooledRefinementJob 48) := [raw20CompactJob1392,raw20CompactJob1394,raw20CompactJob1396,raw20CompactJob1398]
theorem raw20_compact_checked_79 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup79=true := by decide +kernel
#print axioms raw20_compact_checked_79
end FullTurnCertificate
