import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup108 : List (PooledRefinementJob 48) := [raw20CompactJob2126,raw20CompactJob2135,raw20CompactJob2144,raw20CompactJob2156]
theorem raw20_compact_checked_108 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup108=true := by decide +kernel
#print axioms raw20_compact_checked_108
end FullTurnCertificate
