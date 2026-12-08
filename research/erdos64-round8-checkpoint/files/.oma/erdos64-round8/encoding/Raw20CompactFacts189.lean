import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup189 : List (PooledRefinementJob 48) := [raw20CompactJob4349,raw20CompactJob4358,raw20CompactJob4368,raw20CompactJob4375]
theorem raw20_compact_checked_189 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup189=true := by decide +kernel
#print axioms raw20_compact_checked_189
end FullTurnCertificate
