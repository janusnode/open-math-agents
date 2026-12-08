import Raw21UniformArc24Data
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_root_eq : raw21ChunkNode0.assignment=raw21ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
