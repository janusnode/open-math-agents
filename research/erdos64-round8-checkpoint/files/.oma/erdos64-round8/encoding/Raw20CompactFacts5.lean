import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup5 : List (PooledRefinementJob 48) := [raw20CompactJob73,raw20CompactJob76,raw20CompactJob79,raw20CompactJob82]
theorem raw20_compact_checked_5 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup5=true := by decide +kernel
#print axioms raw20_compact_checked_5
end FullTurnCertificate
