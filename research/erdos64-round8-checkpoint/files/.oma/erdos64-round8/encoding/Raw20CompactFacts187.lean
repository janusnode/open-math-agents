import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup187 : List (PooledRefinementJob 48) := [raw20CompactJob4281,raw20CompactJob4288,raw20CompactJob4295,raw20CompactJob4302]
theorem raw20_compact_checked_187 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup187=true := by decide +kernel
#print axioms raw20_compact_checked_187
end FullTurnCertificate
