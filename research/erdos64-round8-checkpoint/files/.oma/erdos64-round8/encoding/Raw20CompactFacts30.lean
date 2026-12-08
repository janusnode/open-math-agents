import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup30 : List (PooledRefinementJob 48) := [raw20CompactJob421,raw20CompactJob464,raw20CompactJob534,raw20CompactJob586]
theorem raw20_compact_checked_30 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup30=true := by decide +kernel
#print axioms raw20_compact_checked_30
end FullTurnCertificate
