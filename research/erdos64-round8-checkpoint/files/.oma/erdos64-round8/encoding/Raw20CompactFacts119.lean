import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup119 : List (PooledRefinementJob 48) := [raw20CompactJob2752,raw20CompactJob2810,raw20CompactJob2862,raw20CompactJob2892]
theorem raw20_compact_checked_119 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup119=true := by decide +kernel
#print axioms raw20_compact_checked_119
end FullTurnCertificate
