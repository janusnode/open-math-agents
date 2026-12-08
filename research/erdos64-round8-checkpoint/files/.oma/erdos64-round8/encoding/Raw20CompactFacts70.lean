import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup70 : List (PooledRefinementJob 48) := [raw20CompactJob1253,raw20CompactJob1255,raw20CompactJob1257,raw20CompactJob1259]
theorem raw20_compact_checked_70 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup70=true := by decide +kernel
#print axioms raw20_compact_checked_70
end FullTurnCertificate
