import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup64 : List (PooledRefinementJob 48) := [raw20CompactJob1183,raw20CompactJob1185,raw20CompactJob1187,raw20CompactJob1190]
theorem raw20_compact_checked_64 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup64=true := by decide +kernel
#print axioms raw20_compact_checked_64
end FullTurnCertificate
