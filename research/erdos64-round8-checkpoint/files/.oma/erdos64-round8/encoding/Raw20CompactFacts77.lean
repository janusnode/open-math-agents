import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup77 : List (PooledRefinementJob 48) := [raw20CompactJob1329,raw20CompactJob1377,raw20CompactJob1380,raw20CompactJob1382]
theorem raw20_compact_checked_77 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup77=true := by decide +kernel
#print axioms raw20_compact_checked_77
end FullTurnCertificate
