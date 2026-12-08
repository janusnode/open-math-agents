import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup89 : List (PooledRefinementJob 48) := [raw20CompactJob1507,raw20CompactJob1510,raw20CompactJob1513,raw20CompactJob1516]
theorem raw20_compact_checked_89 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup89=true := by decide +kernel
#print axioms raw20_compact_checked_89
end FullTurnCertificate
