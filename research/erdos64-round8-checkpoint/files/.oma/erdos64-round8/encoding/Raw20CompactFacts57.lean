import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup57 : List (PooledRefinementJob 48) := [raw20CompactJob1105,raw20CompactJob1108,raw20CompactJob1111,raw20CompactJob1114]
theorem raw20_compact_checked_57 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup57=true := by decide +kernel
#print axioms raw20_compact_checked_57
end FullTurnCertificate
