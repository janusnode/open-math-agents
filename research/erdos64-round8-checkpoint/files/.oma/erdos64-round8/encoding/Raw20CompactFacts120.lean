import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup120 : List (PooledRefinementJob 48) := [raw20CompactJob2971,raw20CompactJob2975,raw20CompactJob2977,raw20CompactJob2979]
theorem raw20_compact_checked_120 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup120=true := by decide +kernel
#print axioms raw20_compact_checked_120
end FullTurnCertificate
