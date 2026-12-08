import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup112 : List (PooledRefinementJob 48) := [raw20CompactJob2286,raw20CompactJob2295,raw20CompactJob2304,raw20CompactJob2313]
theorem raw20_compact_checked_112 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup112=true := by decide +kernel
#print axioms raw20_compact_checked_112
end FullTurnCertificate
