import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup194 : List (PooledRefinementJob 48) := [raw20CompactJob4508,raw20CompactJob4515,raw20CompactJob4522,raw20CompactJob4529]
theorem raw20_compact_checked_194 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup194=true := by decide +kernel
#print axioms raw20_compact_checked_194
end FullTurnCertificate
