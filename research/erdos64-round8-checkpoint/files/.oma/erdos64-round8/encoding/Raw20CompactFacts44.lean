import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup44 : List (PooledRefinementJob 48) := [raw20CompactJob964,raw20CompactJob966,raw20CompactJob968,raw20CompactJob970]
theorem raw20_compact_checked_44 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup44=true := by decide +kernel
#print axioms raw20_compact_checked_44
end FullTurnCertificate
