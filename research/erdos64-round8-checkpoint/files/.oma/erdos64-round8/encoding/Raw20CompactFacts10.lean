import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup10 : List (PooledRefinementJob 48) := [raw20CompactJob133,raw20CompactJob136,raw20CompactJob139,raw20CompactJob142]
theorem raw20_compact_checked_10 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup10=true := by decide +kernel
#print axioms raw20_compact_checked_10
end FullTurnCertificate
