import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup33 : List (PooledRefinementJob 48) := [raw20CompactJob843,raw20CompactJob845,raw20CompactJob847,raw20CompactJob849]
theorem raw20_compact_checked_33 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup33=true := by decide +kernel
#print axioms raw20_compact_checked_33
end FullTurnCertificate
