import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup180 : List (PooledRefinementJob 48) := [raw20CompactJob4104,raw20CompactJob4107,raw20CompactJob4110,raw20CompactJob4113]
theorem raw20_compact_checked_180 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup180=true := by decide +kernel
#print axioms raw20_compact_checked_180
end FullTurnCertificate
