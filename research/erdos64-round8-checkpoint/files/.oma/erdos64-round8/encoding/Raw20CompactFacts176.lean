import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup176 : List (PooledRefinementJob 48) := [raw20CompactJob4064,raw20CompactJob4067,raw20CompactJob4070,raw20CompactJob4075]
theorem raw20_compact_checked_176 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup176=true := by decide +kernel
#print axioms raw20_compact_checked_176
end FullTurnCertificate
