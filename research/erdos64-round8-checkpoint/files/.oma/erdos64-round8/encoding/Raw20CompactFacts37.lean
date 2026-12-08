import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup37 : List (PooledRefinementJob 48) := [raw20CompactJob883,raw20CompactJob886,raw20CompactJob889,raw20CompactJob892]
theorem raw20_compact_checked_37 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup37=true := by decide +kernel
#print axioms raw20_compact_checked_37
end FullTurnCertificate
