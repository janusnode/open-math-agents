import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup186 : List (PooledRefinementJob 48) := [raw20CompactJob4232,raw20CompactJob4239,raw20CompactJob4246,raw20CompactJob4274]
theorem raw20_compact_checked_186 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup186=true := by decide +kernel
#print axioms raw20_compact_checked_186
end FullTurnCertificate
