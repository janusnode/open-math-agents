import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup86 : List (PooledRefinementJob 48) := [raw20CompactJob1471,raw20CompactJob1474,raw20CompactJob1477,raw20CompactJob1480]
theorem raw20_compact_checked_86 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup86=true := by decide +kernel
#print axioms raw20_compact_checked_86
end FullTurnCertificate
