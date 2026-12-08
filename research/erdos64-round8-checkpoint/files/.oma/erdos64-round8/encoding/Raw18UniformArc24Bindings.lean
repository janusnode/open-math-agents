import Raw18UniformArc24Data
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_root_eq : raw18ChunkNode0.assignment=raw18ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
