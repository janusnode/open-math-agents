import Raw14Word24Context
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14Word24Stage : HybridStage 51 := ⟨raw14EdgeValues,raw14ChunkTargets,raw14PooledWords,raw14ChunkPrune,8⟩
def raw14Word24Context0 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport0,raw14ChunkRefFace0,raw14ChunkPlan1,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context2 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context3 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1050 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1051 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1052 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Jobs0 : List ℕ := [0x9fb00a34]
def raw14Word24Jobs1 : List ℕ := [0x2d00a20011e1,0x78007c002d00b80021e4,0x6a006a003c003c002223,0x7e003c001232]
def raw14Word24Jobs2 : List ℕ := [0x91009800121200a5a7002993,0x120082001194]
def raw14Word24Jobs3 : List ℕ := [0x5c005c005d005d005b005b00660066000100010069006900670067006800680071007100700070005e73005e7300b996]
def raw14Word24Jobs4 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c005197]
def raw14Word24Jobs5 : List ℕ := [0x92009900720072008400840031d5,0x6e006e004200420021d6]
def raw14Word24Jobs6 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c000c000c0061d8]
def raw14Word24Jobs7 : List ℕ := [0x8700bd0011db,0x46008900010001004600890031de,0x1300820011e1]
def raw14Word24Jobs8 : List ℕ := [0x94009b001300400021e4,0x93009a001300400021e5]
def raw14Word24Jobs9 : List ℕ := [0x1000110021002100210021006c006c006b006b00100011006217]
def raw14Word24Jobs10 : List ℕ := [0x1d001d001d001d006200620061006100100011005218]
def raw14Word24Jobs11 : List ℕ := [0x20003001400140014001400321d,0x6f006f00420085002223]
def raw14Word24Jobs12 : List ℕ := [0x95009c006d006d00830083003226,0xba001400122c,0x3a003d001232,0x3a003d001233]
def raw14Word24Jobs13 : List ℕ := [0x9000900090009001e001e0077007b0002000300090009001e001e006400640076007a006300630079007d00b265]
def raw14Word24Jobs14 : List ℕ := [0x65006500a800a9002274]
def raw14Word24Jobs15 : List ℕ := [0xb700b4b600b1b3002000,0x5f74005f74001945,0x272b00273f001946]
def raw14Word24Jobs16 : List ℕ := [0x6075006075001948,0x282b00283f001949,0x1c22001c22001987,0xd000d001188]
def raw14Word24Jobs17 : List ℕ := [0x283900284300198a,0x39004300118b,0x20200030300198d,0x2000300118e]
def raw14Word24Jobs18 : List ℕ := [0x202000303001990,0x300030001191,0x272c0027ab001993,0x2c00a3001194]
def raw14Word24Jobs19 : List ℕ := [0x1c22001c22001996,0xe000e001197,0xe000e0011c9,0x3300360011ca,0x3300360011cc]
def raw14Word24Jobs20 : List ℕ := [0x3100470011cf,0x3100470011d0,0x3000300011d2,0xd000d0011d5,0xa000a0011d6,0xe000e0011d8]
def raw14Word24Jobs21 : List ℕ := [0xb000b0011d9,0x8b008b0011db,0x8c00c00011de,0xf000f0011df,0x2300250011e1,0xd000d0011e4]
def raw14Word24Jobs22 : List ℕ := [0x2300250011e5,0xb000b00120b,0xa000ae00120c,0xf000f001211,0x10001001212,0x240026001217]
def raw14Word24Jobs23 : List ℕ := [0x240026001218,0xb000b00121a,0x2f002f00121d,0xf000f001220,0xa000a001223,0x340037001226]
def raw14Word24Jobs24 : List ℕ := [0x340037001227,0x2f002f00122c,0x1000100122d,0xa000a001232,0x7f003b001233,0xac00ad001259]
def raw14Word24Jobs25 : List ℕ := [0x2e002e00125a,0x1000100125f,0x3200350038001a65,0x3200350038001a68,0x1000100126e]
def raw14Word24Jobs26 : List ℕ := [0x3b003b001274,0x2e002e001275,0x900097009e001aa7,0x8f0096009d001ab6]
def raw14Word24Jobs27 : List ℕ := [0x2daf09e1,0x787c2da411e4,0x4f4f41411223,0x7e410a32]
def raw14Word24Jobs28 : List ℕ := [0x12a60993,0x12810994,0x4d4d4e4e5656555558582996,0x171706061197,0x5757868611d5]
def raw14Word24Jobs29 : List ℕ := [0x5353444411d6,0x17170606060619d8,0x87be09db,0x46bc09de,0x138109e1,0x134009e4,0x2a2a09e5]
def raw14Word24Jobs30 : List ℕ := [0x181818185151505010112a17,0x151515154949484810112a18]
def raw14Word24Jobs31 : List ℕ := [0x203454545881a1d,0x545444851223,0x52522a2a1226,0xb9880a2c,0x3a3d0a32,0x29290a33]
def raw14Word24Jobs32 : List ℕ := [0x40404041616777b0203040416164b4b767a4a4a797d5a65]
def raw14Word24Jobs33 : List ℕ := [0x4c4c29291274]
def raw14Word24Jobs34 : List ℕ := [0xa1b5b20c00,0x59590945,0x2b800946,0x5a5a0948,0x2b3f0949,0x19190987,0x7070988,0x3943098a,0x2c2098d,0x203098e,0x2c10990]
def raw14Word24Jobs35 : List ℕ := [0x2c800993,0x2caa0994,0x19190996,0x8080997,0x80809c9,0x333609ca,0x318e09cf,0x314709d0,0x70709d5,0x50509d6,0x80809d8,0xbfbb09db]
def raw14Word24Jobs36 : List ℕ := [0x8c8e09de,0x232509e1,0x70709e4,0x232509e5,0x24260a17,0x24260a18,0x8a8d0a1d,0x5050a23,0x34370a26,0x8a8d0a2c,0x5050a32,0x7f3e0a33]
def raw14Word24Jobs37 : List ℕ := [0x3235380e65,0x3e3e0a74]
def raw14ChunkNode1052 : AssignmentTree 51 := raw14Word24Context1052.node (((raw14Word24Jobs34.map raw14Word24Context1052.tree)++(raw14Word24Jobs35.map raw14Word24Context1052.tree))++((raw14Word24Jobs36.map raw14Word24Context1052.tree)++(raw14Word24Jobs37.map raw14Word24Context1052.tree)))
def raw14ChunkNode1051 : AssignmentTree 51 := raw14Word24Context1051.node (([raw14ChunkNode1052]++((raw14Word24Jobs28.map raw14Word24Context1051.tree)++(raw14Word24Jobs29.map raw14Word24Context1051.tree)))++(((raw14Word24Jobs30.map raw14Word24Context1051.tree)++(raw14Word24Jobs31.map raw14Word24Context1051.tree))++((raw14Word24Jobs32.map raw14Word24Context1051.tree)++(raw14Word24Jobs33.map raw14Word24Context1051.tree))))
def raw14ChunkNode1050 : AssignmentTree 51 := raw14Word24Context1050.node ([raw14ChunkNode1051]++(raw14Word24Jobs27.map raw14Word24Context1050.tree))
def raw14ChunkNode3 : AssignmentTree 51 := raw14Word24Context3.node ((((raw14Word24Jobs15.map raw14Word24Context3.tree)++((raw14Word24Jobs16.map raw14Word24Context3.tree)++(raw14Word24Jobs17.map raw14Word24Context3.tree)))++((raw14Word24Jobs18.map raw14Word24Context3.tree)++((raw14Word24Jobs19.map raw14Word24Context3.tree)++(raw14Word24Jobs20.map raw14Word24Context3.tree))))++(((raw14Word24Jobs21.map raw14Word24Context3.tree)++((raw14Word24Jobs22.map raw14Word24Context3.tree)++(raw14Word24Jobs23.map raw14Word24Context3.tree)))++((raw14Word24Jobs24.map raw14Word24Context3.tree)++((raw14Word24Jobs25.map raw14Word24Context3.tree)++(raw14Word24Jobs26.map raw14Word24Context3.tree)))))
def raw14ChunkNode2 : AssignmentTree 51 := raw14Word24Context2.node ((([raw14ChunkNode3]++((raw14Word24Jobs2.map raw14Word24Context2.tree)++(raw14Word24Jobs3.map raw14Word24Context2.tree)))++(((raw14Word24Jobs4.map raw14Word24Context2.tree)++(raw14Word24Jobs5.map raw14Word24Context2.tree))++((raw14Word24Jobs6.map raw14Word24Context2.tree)++(raw14Word24Jobs7.map raw14Word24Context2.tree))))++(((raw14Word24Jobs8.map raw14Word24Context2.tree)++((raw14Word24Jobs9.map raw14Word24Context2.tree)++(raw14Word24Jobs10.map raw14Word24Context2.tree)))++(((raw14Word24Jobs11.map raw14Word24Context2.tree)++(raw14Word24Jobs12.map raw14Word24Context2.tree))++((raw14Word24Jobs13.map raw14Word24Context2.tree)++(raw14Word24Jobs14.map raw14Word24Context2.tree)))))
def raw14ChunkNode1 : AssignmentTree 51 := raw14Word24Context1.node ([raw14ChunkNode2]++(raw14Word24Jobs1.map raw14Word24Context1.tree))
def raw14ChunkNode0 : AssignmentTree 51 := raw14Word24Context0.node ([raw14ChunkNode1]++([raw14ChunkNode1050]++(raw14Word24Jobs0.map raw14Word24Context0.tree)))
end FullTurnCertificate
