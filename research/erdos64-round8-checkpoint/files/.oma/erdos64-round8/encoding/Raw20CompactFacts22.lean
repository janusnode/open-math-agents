import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup22 : List (PooledRefinementJob 48) := [raw20CompactJob283,raw20CompactJob287,raw20CompactJob291,raw20CompactJob295]
theorem raw20_compact_checked_22 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup22=true := by decide +kernel
#print axioms raw20_compact_checked_22
end FullTurnCertificate
