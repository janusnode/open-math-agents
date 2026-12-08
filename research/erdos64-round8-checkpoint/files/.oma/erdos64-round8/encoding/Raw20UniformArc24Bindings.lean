import Raw20UniformArc24Data
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_root_eq : raw20ChunkNode0.assignment=raw20ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate
