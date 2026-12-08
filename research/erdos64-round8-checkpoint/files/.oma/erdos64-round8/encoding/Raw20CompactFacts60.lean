import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup60 : List (PooledRefinementJob 48) := [raw20CompactJob1141,raw20CompactJob1144,raw20CompactJob1147,raw20CompactJob1150]
theorem raw20_compact_checked_60 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup60=true := by decide +kernel
#print axioms raw20_compact_checked_60
end FullTurnCertificate
