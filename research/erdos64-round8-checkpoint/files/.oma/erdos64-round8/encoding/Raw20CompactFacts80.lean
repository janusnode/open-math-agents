import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup80 : List (PooledRefinementJob 48) := [raw20CompactJob1400,raw20CompactJob1402,raw20CompactJob1405,raw20CompactJob1408]
theorem raw20_compact_checked_80 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup80=true := by decide +kernel
#print axioms raw20_compact_checked_80
end FullTurnCertificate
