import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup152 : List (PooledRefinementJob 48) := [raw20CompactJob3602,raw20CompactJob3605,raw20CompactJob3608,raw20CompactJob3611]
theorem raw20_compact_checked_152 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup152=true := by decide +kernel
#print axioms raw20_compact_checked_152
end FullTurnCertificate
