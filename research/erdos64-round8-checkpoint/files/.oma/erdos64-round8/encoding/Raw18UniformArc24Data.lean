import Raw18UniformArc24Context
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18UniformArc24Stage : HybridStage 44 := ⟨raw18EdgeValues,raw18ChunkTargets,raw18PooledWords,raw18ChunkPrune,7⟩
def raw18UniformArc24Context0 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport0,raw18ChunkRefFace0,raw18ChunkPlan1,packedAssignment 0xfffffffffffffda556⟩
def raw18UniformArc24Context1 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport1,raw18ChunkRefFace1,raw18ChunkPlan2,packedAssignment 0xfffffffffffffda556⟩
def raw18UniformArc24Context2 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport2,raw18ChunkRefFace2,raw18ChunkPlan3,packedAssignment 0xfffffffffffffda556⟩
def raw18UniformArc24Context3 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0xfffffffffffffda556⟩
def raw18UniformArc24Context4 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xfffffffffffffda556⟩
def raw18UniformArc24Context191 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xffffffffffff6da556⟩
def raw18UniformArc24Context378 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0x5ffffffffffffda556⟩
def raw18UniformArc24Context379 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5ffffffffffffda556⟩
def raw18UniformArc24Context566 : PatternContext 44 := ⟨raw18UniformArc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5fffffffffff6da556⟩
def raw18UniformArc24Jobs0 : List ℕ := [0x21d,0x22c]
def raw18UniformArc24Jobs1 : List ℕ := [0x1db,0x1de]
def raw18UniformArc24Jobs2 : List ℕ := [0x102222445e4c79c993369090a9550c18288c921515c00]
def raw18UniformArc24Jobs3 : List ℕ := [0x388050a5c10218285392d8d,0x1c01a0d8e]
def raw18UniformArc24Jobs4 : List ℕ := [0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104b20dcf,0x3105d0,0x2009b0dd2,0x4862d0dd5]
def raw18UniformArc24Jobs5 : List ℕ := [0x4c6ad0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441f0e11,0x441f0e12,0x349ab0e17,0x242310e1d]
def raw18UniformArc24Jobs6 : List ℕ := [0x2424a0e20,0x3092b0e26,0x39e0e2c,0x39e0e2d,0xc30d2a2c18b22187be2e5f]
def raw18UniformArc24Jobs7 : List ℕ := [0x828c2a2810a201473d2e6e]
def raw18UniformArc24Jobs8 : List ℕ := [0xfe1a1425e6479a952b59090a1450bd7a88c921525c00]
def raw18UniformArc24Jobs9 : List ℕ := [0x388050a5c10218285392d8d,0x1c01a0d8e]
def raw18UniformArc24Jobs10 : List ℕ := [0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104ae0dcf,0x2e05d0,0x2009b0dd2,0x4862c0dd5]
def raw18UniformArc24Jobs11 : List ℕ := [0x4c6ac0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441d0e11,0x441d0e12,0x349ab0e17,0x242310e1d]
def raw18UniformArc24Jobs12 : List ℕ := [0x242340e20,0x3092b0e26,0x39c0e2c,0x39c0e2d,0xc30d282c18b22187bc2e5f]
def raw18UniformArc24Jobs13 : List ℕ := [0x828c282810a201473b2e6e]
def raw18UniformArc24Jobs14 : List ℕ := [0x102222445a4a99c993366c8ca954ea58278a8e0d05c00]
def raw18UniformArc24Jobs15 : List ℕ := [0x388050a5810218285372d8d,0x1c0180d8e]
def raw18UniformArc24Jobs16 : List ℕ := [0x3c8860c581831a2c5b82d90,0x200990d91,0x104cf0dcf,0x2005d0,0x200990dd2,0x4862d0dd5]
def raw18UniformArc24Jobs17 : List ℕ := [0x4c6ad0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441f0e11,0x441f0e12,0x349aa0e17,0x242200e1d]
def raw18UniformArc24Jobs18 : List ℕ := [0x2424a0e20,0x3092a0e26,0x39e0e2c,0x39e0e2d,0xc30d2a2c18b22187be2e5f]
def raw18UniformArc24Jobs19 : List ℕ := [0x828c2a2810a201473d2e6e]
def raw18UniformArc24Jobs20 : List ℕ := [0xfe1a1425a6299a952b56a8ca144ea57a78a8e0d35c00]
def raw18UniformArc24Jobs21 : List ℕ := [0x388050a5810218285372d8d,0x1c0180d8e]
def raw18UniformArc24Jobs22 : List ℕ := [0x3c8860c581831a2c5b82d90,0x200990d91,0x104ae0dcf,0x2005d0,0x200990dd2,0x4862c0dd5]
def raw18UniformArc24Jobs23 : List ℕ := [0x4c6ac0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441d0e11,0x441d0e12,0x349aa0e17,0x242200e1d]
def raw18UniformArc24Jobs24 : List ℕ := [0x242330e20,0x3092a0e26,0x39c0e2c,0x39c0e2d,0xc30d282c18b22187bc2e5f]
def raw18UniformArc24Jobs25 : List ℕ := [0x828c282810a201473b2e6e]
def raw18ChunkNode566 : AssignmentTree 44 := raw18UniformArc24Context566.node (((raw18UniformArc24Jobs20.map raw18UniformArc24Context566.tree)++((raw18UniformArc24Jobs21.map raw18UniformArc24Context566.tree)++(raw18UniformArc24Jobs22.map raw18UniformArc24Context566.tree)))++((raw18UniformArc24Jobs23.map raw18UniformArc24Context566.tree)++((raw18UniformArc24Jobs24.map raw18UniformArc24Context566.tree)++(raw18UniformArc24Jobs25.map raw18UniformArc24Context566.tree))))
def raw18ChunkNode379 : AssignmentTree 44 := raw18UniformArc24Context379.node (((raw18UniformArc24Jobs14.map raw18UniformArc24Context379.tree)++((raw18UniformArc24Jobs15.map raw18UniformArc24Context379.tree)++(raw18UniformArc24Jobs16.map raw18UniformArc24Context379.tree)))++((raw18UniformArc24Jobs17.map raw18UniformArc24Context379.tree)++((raw18UniformArc24Jobs18.map raw18UniformArc24Context379.tree)++(raw18UniformArc24Jobs19.map raw18UniformArc24Context379.tree))))
def raw18ChunkNode378 : AssignmentTree 44 := raw18UniformArc24Context378.node ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := raw18UniformArc24Context191.node (((raw18UniformArc24Jobs8.map raw18UniformArc24Context191.tree)++((raw18UniformArc24Jobs9.map raw18UniformArc24Context191.tree)++(raw18UniformArc24Jobs10.map raw18UniformArc24Context191.tree)))++((raw18UniformArc24Jobs11.map raw18UniformArc24Context191.tree)++((raw18UniformArc24Jobs12.map raw18UniformArc24Context191.tree)++(raw18UniformArc24Jobs13.map raw18UniformArc24Context191.tree))))
def raw18ChunkNode4 : AssignmentTree 44 := raw18UniformArc24Context4.node (((raw18UniformArc24Jobs2.map raw18UniformArc24Context4.tree)++((raw18UniformArc24Jobs3.map raw18UniformArc24Context4.tree)++(raw18UniformArc24Jobs4.map raw18UniformArc24Context4.tree)))++((raw18UniformArc24Jobs5.map raw18UniformArc24Context4.tree)++((raw18UniformArc24Jobs6.map raw18UniformArc24Context4.tree)++(raw18UniformArc24Jobs7.map raw18UniformArc24Context4.tree))))
def raw18ChunkNode3 : AssignmentTree 44 := raw18UniformArc24Context3.node ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := raw18UniformArc24Context2.node ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := raw18UniformArc24Context1.node ([raw18ChunkNode2]++(raw18UniformArc24Jobs1.map raw18UniformArc24Context1.tree))
def raw18ChunkNode0 : AssignmentTree 44 := raw18UniformArc24Context0.node ([raw18ChunkNode1]++(raw18UniformArc24Jobs0.map raw18UniformArc24Context0.tree))
end FullTurnCertificate
