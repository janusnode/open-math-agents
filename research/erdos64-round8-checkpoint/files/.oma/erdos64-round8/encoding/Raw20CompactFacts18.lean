import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup18 : List (PooledRefinementJob 48) := [raw20CompactJob229,raw20CompactJob232,raw20CompactJob235,raw20CompactJob238]
theorem raw20_compact_checked_18 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup18=true := by decide +kernel
#print axioms raw20_compact_checked_18
end FullTurnCertificate
