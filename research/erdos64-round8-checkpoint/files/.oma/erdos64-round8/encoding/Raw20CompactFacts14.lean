import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup14 : List (PooledRefinementJob 48) := [raw20CompactJob181,raw20CompactJob184,raw20CompactJob187,raw20CompactJob190]
theorem raw20_compact_checked_14 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup14=true := by decide +kernel
#print axioms raw20_compact_checked_14
end FullTurnCertificate
