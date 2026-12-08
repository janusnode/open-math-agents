import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup20 : List (PooledRefinementJob 48) := [raw20CompactJob253,raw20CompactJob256,raw20CompactJob259,raw20CompactJob263]
theorem raw20_compact_checked_20 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup20=true := by decide +kernel
#print axioms raw20_compact_checked_20
end FullTurnCertificate
