import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup42 : List (PooledRefinementJob 48) := [raw20CompactJob943,raw20CompactJob946,raw20CompactJob951,raw20CompactJob954]
theorem raw20_compact_checked_42 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup42=true := by decide +kernel
#print axioms raw20_compact_checked_42
end FullTurnCertificate
