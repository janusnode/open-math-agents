import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup19 : List (PooledRefinementJob 48) := [raw20CompactJob241,raw20CompactJob244,raw20CompactJob247,raw20CompactJob250]
theorem raw20_compact_checked_19 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup19=true := by decide +kernel
#print axioms raw20_compact_checked_19
end FullTurnCertificate
