import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup185 : List (PooledRefinementJob 48) := [raw20CompactJob4164,raw20CompactJob4174,raw20CompactJob4184,raw20CompactJob4210]
theorem raw20_compact_checked_185 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup185=true := by decide +kernel
#print axioms raw20_compact_checked_185
end FullTurnCertificate
