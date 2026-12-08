import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup169 : List (PooledRefinementJob 48) := [raw20CompactJob3980,raw20CompactJob3983,raw20CompactJob3986,raw20CompactJob3989]
theorem raw20_compact_checked_169 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup169=true := by decide +kernel
#print axioms raw20_compact_checked_169
end FullTurnCertificate
