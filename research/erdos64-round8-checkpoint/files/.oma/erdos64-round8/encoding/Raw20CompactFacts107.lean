import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup107 : List (PooledRefinementJob 48) := [raw20CompactJob2066,raw20CompactJob2075,raw20CompactJob2084,raw20CompactJob2108]
theorem raw20_compact_checked_107 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup107=true := by decide +kernel
#print axioms raw20_compact_checked_107
end FullTurnCertificate
