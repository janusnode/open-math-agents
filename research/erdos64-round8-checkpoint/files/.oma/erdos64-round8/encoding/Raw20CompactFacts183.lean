import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup183 : List (PooledRefinementJob 48) := [raw20CompactJob4140,raw20CompactJob4143,raw20CompactJob4146,raw20CompactJob4149]
theorem raw20_compact_checked_183 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup183=true := by decide +kernel
#print axioms raw20_compact_checked_183
end FullTurnCertificate
