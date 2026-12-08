import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup55 : List (PooledRefinementJob 48) := [raw20CompactJob1083,raw20CompactJob1085,raw20CompactJob1087,raw20CompactJob1090]
theorem raw20_compact_checked_55 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup55=true := by decide +kernel
#print axioms raw20_compact_checked_55
end FullTurnCertificate
