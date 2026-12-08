import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup48 : List (PooledRefinementJob 48) := [raw20CompactJob1006,raw20CompactJob1009,raw20CompactJob1012,raw20CompactJob1015]
theorem raw20_compact_checked_48 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup48=true := by decide +kernel
#print axioms raw20_compact_checked_48
end FullTurnCertificate
