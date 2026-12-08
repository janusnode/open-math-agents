import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup172 : List (PooledRefinementJob 48) := [raw20CompactJob4016,raw20CompactJob4019,raw20CompactJob4022,raw20CompactJob4025]
theorem raw20_compact_checked_172 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup172=true := by decide +kernel
#print axioms raw20_compact_checked_172
end FullTurnCertificate
