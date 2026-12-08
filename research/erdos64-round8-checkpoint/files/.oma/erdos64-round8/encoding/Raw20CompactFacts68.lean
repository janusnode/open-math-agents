import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup68 : List (PooledRefinementJob 48) := [raw20CompactJob1229,raw20CompactJob1232,raw20CompactJob1235,raw20CompactJob1238]
theorem raw20_compact_checked_68 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup68=true := by decide +kernel
#print axioms raw20_compact_checked_68
end FullTurnCertificate
