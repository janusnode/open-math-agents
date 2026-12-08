import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup140 : List (PooledRefinementJob 48) := [raw20CompactJob3467,raw20CompactJob3470,raw20CompactJob3473,raw20CompactJob3476]
theorem raw20_compact_checked_140 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup140=true := by decide +kernel
#print axioms raw20_compact_checked_140
end FullTurnCertificate
