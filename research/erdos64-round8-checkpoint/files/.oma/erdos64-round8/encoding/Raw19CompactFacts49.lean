import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup49 : List (PooledRefinementJob 48) := [raw19CompactJob4170,raw19CompactJob4214,raw19CompactJob4243,raw19CompactJob4278]
theorem raw19_compact_checked_49 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup49=true := by decide +kernel
#print axioms raw19_compact_checked_49
end FullTurnCertificate
