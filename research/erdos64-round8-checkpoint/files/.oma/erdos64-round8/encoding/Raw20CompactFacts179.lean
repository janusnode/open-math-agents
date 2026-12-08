import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup179 : List (PooledRefinementJob 48) := [raw20CompactJob4094,raw20CompactJob4096,raw20CompactJob4098,raw20CompactJob4101]
theorem raw20_compact_checked_179 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup179=true := by decide +kernel
#print axioms raw20_compact_checked_179
end FullTurnCertificate
