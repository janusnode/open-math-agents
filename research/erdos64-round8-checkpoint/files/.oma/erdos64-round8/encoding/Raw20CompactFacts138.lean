import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup138 : List (PooledRefinementJob 48) := [raw20CompactJob3448,raw20CompactJob3450,raw20CompactJob3452,raw20CompactJob3454]
theorem raw20_compact_checked_138 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup138=true := by decide +kernel
#print axioms raw20_compact_checked_138
end FullTurnCertificate
