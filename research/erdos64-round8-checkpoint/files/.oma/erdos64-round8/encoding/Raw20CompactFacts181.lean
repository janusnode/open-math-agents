import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup181 : List (PooledRefinementJob 48) := [raw20CompactJob4116,raw20CompactJob4119,raw20CompactJob4122,raw20CompactJob4125]
theorem raw20_compact_checked_181 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup181=true := by decide +kernel
#print axioms raw20_compact_checked_181
end FullTurnCertificate
