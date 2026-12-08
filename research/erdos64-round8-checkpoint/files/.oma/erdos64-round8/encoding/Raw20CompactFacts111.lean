import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup111 : List (PooledRefinementJob 48) := [raw20CompactJob2250,raw20CompactJob2259,raw20CompactJob2268,raw20CompactJob2277]
theorem raw20_compact_checked_111 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup111=true := by decide +kernel
#print axioms raw20_compact_checked_111
end FullTurnCertificate
