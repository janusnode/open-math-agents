import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup197 : List (PooledRefinementJob 48) := [raw20CompactJob4632,raw20CompactJob4668,raw20CompactJob4704,raw20CompactJob4721]
theorem raw20_compact_checked_197 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup197=true := by decide +kernel
#print axioms raw20_compact_checked_197
end FullTurnCertificate
