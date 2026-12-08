import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup59 : List (PooledRefinementJob 48) := [raw20CompactJob1129,raw20CompactJob1132,raw20CompactJob1135,raw20CompactJob1138]
theorem raw20_compact_checked_59 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup59=true := by decide +kernel
#print axioms raw20_compact_checked_59
end FullTurnCertificate
