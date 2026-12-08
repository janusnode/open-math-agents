import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup106 : List (PooledRefinementJob 48) := [raw20CompactJob2018,raw20CompactJob2036,raw20CompactJob2048,raw20CompactJob2057]
theorem raw20_compact_checked_106 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup106=true := by decide +kernel
#print axioms raw20_compact_checked_106
end FullTurnCertificate
