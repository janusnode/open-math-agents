import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup40 : List (PooledRefinementJob 48) := [raw20CompactJob919,raw20CompactJob922,raw20CompactJob925,raw20CompactJob928]
theorem raw20_compact_checked_40 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup40=true := by decide +kernel
#print axioms raw20_compact_checked_40
end FullTurnCertificate
