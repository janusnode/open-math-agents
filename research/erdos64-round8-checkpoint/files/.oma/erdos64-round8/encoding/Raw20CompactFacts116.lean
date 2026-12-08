import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup116 : List (PooledRefinementJob 48) := [raw20CompactJob2478,raw20CompactJob2494,raw20CompactJob2510,raw20CompactJob2528]
theorem raw20_compact_checked_116 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup116=true := by decide +kernel
#print axioms raw20_compact_checked_116
end FullTurnCertificate
