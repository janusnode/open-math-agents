import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup191 : List (PooledRefinementJob 48) := [raw20CompactJob4410,raw20CompactJob4417,raw20CompactJob4424,raw20CompactJob4436]
theorem raw20_compact_checked_191 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup191=true := by decide +kernel
#print axioms raw20_compact_checked_191
end FullTurnCertificate
