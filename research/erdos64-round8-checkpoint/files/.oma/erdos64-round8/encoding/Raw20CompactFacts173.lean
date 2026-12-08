import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup173 : List (PooledRefinementJob 48) := [raw20CompactJob4028,raw20CompactJob4031,raw20CompactJob4034,raw20CompactJob4037]
theorem raw20_compact_checked_173 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup173=true := by decide +kernel
#print axioms raw20_compact_checked_173
end FullTurnCertificate
