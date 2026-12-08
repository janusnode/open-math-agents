import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup26 : List (PooledRefinementJob 48) := [raw20CompactJob373,raw20CompactJob376,raw20CompactJob379,raw20CompactJob382]
theorem raw20_compact_checked_26 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup26=true := by decide +kernel
#print axioms raw20_compact_checked_26
end FullTurnCertificate
