import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup16 : List (PooledRefinementJob 48) := [raw20CompactJob205,raw20CompactJob208,raw20CompactJob211,raw20CompactJob214]
theorem raw20_compact_checked_16 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup16=true := by decide +kernel
#print axioms raw20_compact_checked_16
end FullTurnCertificate
