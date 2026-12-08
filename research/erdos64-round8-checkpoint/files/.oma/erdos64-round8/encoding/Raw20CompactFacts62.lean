import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup62 : List (PooledRefinementJob 48) := [raw20CompactJob1167,raw20CompactJob1169,raw20CompactJob1171,raw20CompactJob1173]
theorem raw20_compact_checked_62 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup62=true := by decide +kernel
#print axioms raw20_compact_checked_62
end FullTurnCertificate
