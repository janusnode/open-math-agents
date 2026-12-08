import Raw14UniformArc24Data
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_root_eq : raw14ChunkNode0.assignment=raw14ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
