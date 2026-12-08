import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup1 : List (PooledRefinementJob 48) := [raw20CompactJob34,raw20CompactJob36,raw20CompactJob38,raw20CompactJob40]
theorem raw20_compact_checked_1 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup1=true := by decide +kernel
#print axioms raw20_compact_checked_1
end FullTurnCertificate
