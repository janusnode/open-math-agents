import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup65 : List (PooledRefinementJob 48) := [raw20CompactJob1193,raw20CompactJob1196,raw20CompactJob1199,raw20CompactJob1202]
theorem raw20_compact_checked_65 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup65=true := by decide +kernel
#print axioms raw20_compact_checked_65
end FullTurnCertificate
