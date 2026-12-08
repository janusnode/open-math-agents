import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup38 : List (PooledRefinementJob 48) := [raw20CompactJob895,raw20CompactJob898,raw20CompactJob901,raw20CompactJob904]
theorem raw20_compact_checked_38 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup38=true := by decide +kernel
#print axioms raw20_compact_checked_38
end FullTurnCertificate
