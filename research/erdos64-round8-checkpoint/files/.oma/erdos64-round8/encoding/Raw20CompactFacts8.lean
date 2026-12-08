import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup8 : List (PooledRefinementJob 48) := [raw20CompactJob109,raw20CompactJob112,raw20CompactJob115,raw20CompactJob118]
theorem raw20_compact_checked_8 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup8=true := by decide +kernel
#print axioms raw20_compact_checked_8
end FullTurnCertificate
