import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup11 : List (PooledRefinementJob 48) := [raw19CompactJob1171,raw19CompactJob1197,raw19CompactJob1208,raw19CompactJob1225]
theorem raw19_compact_checked_11 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup11=true := by decide +kernel
#print axioms raw19_compact_checked_11
end FullTurnCertificate
