import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup174 : List (PooledRefinementJob 48) := [raw20CompactJob4040,raw20CompactJob4043,raw20CompactJob4046,raw20CompactJob4049]
theorem raw20_compact_checked_174 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup174=true := by decide +kernel
#print axioms raw20_compact_checked_174
end FullTurnCertificate
