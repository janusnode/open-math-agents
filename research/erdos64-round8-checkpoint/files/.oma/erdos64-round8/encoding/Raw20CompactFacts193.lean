import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup193 : List (PooledRefinementJob 48) := [raw20CompactJob4480,raw20CompactJob4487,raw20CompactJob4494,raw20CompactJob4501]
theorem raw20_compact_checked_193 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup193=true := by decide +kernel
#print axioms raw20_compact_checked_193
end FullTurnCertificate
