import Raw18SixContext
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18SixStage : HybridStage 44 := ⟨raw18EdgeValues,raw18ChunkTargets,raw18PooledWords,raw18ChunkPrune,7⟩
def raw18SixContext0 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport0,raw18ChunkRefFace0,raw18ChunkPlan1,packedAssignment 0xfffffffffffffda556⟩
def raw18SixContext1 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport1,raw18ChunkRefFace1,raw18ChunkPlan2,packedAssignment 0xfffffffffffffda556⟩
def raw18SixContext2 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport2,raw18ChunkRefFace2,raw18ChunkPlan3,packedAssignment 0xfffffffffffffda556⟩
def raw18SixContext3 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0xfffffffffffffda556⟩
def raw18SixContext4 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xfffffffffffffda556⟩
def raw18SixContext191 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xffffffffffff6da556⟩
def raw18SixContext378 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0x5ffffffffffffda556⟩
def raw18SixContext379 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5ffffffffffffda556⟩
def raw18SixContext566 : PatternContext 44 := ⟨raw18SixStage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5fffffffffff6da556⟩
def raw18SixJobs0 : List ℕ := [0x21d,0x22c]
def raw18SixJobs1 : List ℕ := [0x1db,0x1de]
def raw18SixJobs2 : List ℕ := [0x102222445e4c79c993369090a9550c18288c921515c00,0x388050a5c10218285392d8d,0x1c01a0d8e,0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104b20dcf,0x3105d0,0x2009b0dd2,0x4862d0dd5,0x4c6ad0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441f0e11,0x441f0e12,0x349ab0e17,0x242310e1d,0x2424a0e20,0x3092b0e26,0x39e0e2c,0x39e0e2d]
def raw18SixJobs3 : List ℕ := [0xc30d2a2c18b22187be2e5f,0x828c2a2810a201473d2e6e]
def raw18SixJobs4 : List ℕ := [0xfe1a1425e6479a952b59090a1450bd7a88c921525c00,0x388050a5c10218285392d8d,0x1c01a0d8e,0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104ae0dcf,0x2e05d0,0x2009b0dd2,0x4862c0dd5,0x4c6ac0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441d0e11,0x441d0e12,0x349ab0e17,0x242310e1d,0x242340e20,0x3092b0e26,0x39c0e2c,0x39c0e2d]
def raw18SixJobs5 : List ℕ := [0xc30d282c18b22187bc2e5f,0x828c282810a201473b2e6e]
def raw18SixJobs6 : List ℕ := [0x102222445a4a99c993366c8ca954ea58278a8e0d05c00,0x388050a5810218285372d8d,0x1c0180d8e,0x3c8860c581831a2c5b82d90,0x200990d91,0x104cf0dcf,0x2005d0,0x200990dd2,0x4862d0dd5,0x4c6ad0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441f0e11,0x441f0e12,0x349aa0e17,0x242200e1d,0x2424a0e20,0x3092a0e26,0x39e0e2c,0x39e0e2d]
def raw18SixJobs7 : List ℕ := [0xc30d2a2c18b22187be2e5f,0x828c2a2810a201473d2e6e]
def raw18SixJobs8 : List ℕ := [0xfe1a1425a6299a952b56a8ca144ea57a78a8e0d35c00,0x388050a5810218285372d8d,0x1c0180d8e,0x3c8860c581831a2c5b82d90,0x200990d91,0x104ae0dcf,0x2005d0,0x200990dd2,0x4862c0dd5,0x4c6ac0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441d0e11,0x441d0e12,0x349aa0e17,0x242200e1d,0x242330e20,0x3092a0e26,0x39c0e2c,0x39c0e2d]
def raw18SixJobs9 : List ℕ := [0xc30d282c18b22187bc2e5f,0x828c282810a201473b2e6e]
def raw18ChunkNode566 : AssignmentTree 44 := raw18SixContext566.node ((raw18SixJobs8.map raw18SixContext566.tree)++(raw18SixJobs9.map raw18SixContext566.tree))
def raw18ChunkNode379 : AssignmentTree 44 := raw18SixContext379.node ((raw18SixJobs6.map raw18SixContext379.tree)++(raw18SixJobs7.map raw18SixContext379.tree))
def raw18ChunkNode378 : AssignmentTree 44 := raw18SixContext378.node ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := raw18SixContext191.node ((raw18SixJobs4.map raw18SixContext191.tree)++(raw18SixJobs5.map raw18SixContext191.tree))
def raw18ChunkNode4 : AssignmentTree 44 := raw18SixContext4.node ((raw18SixJobs2.map raw18SixContext4.tree)++(raw18SixJobs3.map raw18SixContext4.tree))
def raw18ChunkNode3 : AssignmentTree 44 := raw18SixContext3.node ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := raw18SixContext2.node ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := raw18SixContext1.node ([raw18ChunkNode2]++(raw18SixJobs1.map raw18SixContext1.tree))
def raw18ChunkNode0 : AssignmentTree 44 := raw18SixContext0.node ([raw18ChunkNode1]++(raw18SixJobs0.map raw18SixContext0.tree))
end FullTurnCertificate
