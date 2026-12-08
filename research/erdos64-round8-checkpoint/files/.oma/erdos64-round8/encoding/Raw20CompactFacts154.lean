import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup154 : List (PooledRefinementJob 48) := [raw20CompactJob3626,raw20CompactJob3629,raw20CompactJob3632,raw20CompactJob3635]
theorem raw20_compact_checked_154 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup154=true := by decide +kernel
#print axioms raw20_compact_checked_154
end FullTurnCertificate
