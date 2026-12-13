import DuoChain22
import DuoCases22
namespace TwentyTwo.Double.Cert
set_option maxHeartbeats 5200000
set_option maxRecDepth 8400
private theorem forbid0_0 : ¬ Occurs false (bitsOf 2656784) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15149027) (by rw [e];decide +kernel)

private theorem s0_1_0 : Secured false (bitsOf 3062288) (turn false (bitsOf 3062288) 0) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x1083f90f693ea0c680016d443000f7327000e401a58906001e805534a1fc4708000b400a1c89c00399100016e489546001ed4c000b67618007b360fae3d61c20002d002840121006940395f2000290199728000a6c6dfbc47b400148013b910005200becd40014c4ce001cf186001cd99c003500f66903000e40ee5e239f1e407f63ab8f0a39e9e11e9cde800168014200908032a010aca46001c8062a01c8808220246c20001480aeb0a790f2435a634000b6a218007b8f38007200d2c483000f4029de738006b6e7000d6dc3000e6c83dc0eca7a59e22f018007a0058cd07000f401a98580016c409a07e12c60005bbd3800720090d50f117e0002d002866838007a00cc8070a01fc80dbb270f8001b1e1e460005a0058d6472636a3f094e8c003df18c0039004c401b10089402a5dc1c0039013d40c990346411f5dc38006a0970c90c0035) (by decide +kernel)⟩
private theorem s0_1_11 : Secured false (bitsOf 3062288) (turn false (bitsOf 3062288) 11) :=
  ⟨.block (n:=15) (q:=0x1083f90f693ea0c680016d443000f7327000e401a58906001e805534a1fc4708000b400a1c89c00399100016e489546001ed4c000b67618007b360fae3d61c20002d002840121006940395f2000290199728000a6c6dfbc47b400148013b910005200becd40014c4ce001cf186001cd99c003500f66903000e40ee5e239f1e407f63ab8f0a39e9e11e9cde800168014200908032a010aca46001c8062a01c8808220246c20001480aeb0a790f2435a634000b6a218007b8f38007200d2c483000f4029de738006b6e7000d6dc3000e6c83dc0eca7a59e22f018007a0058cd07000f401a98580016c409a07e12c60005bbd3800720090d50f117e0002d002866838007a00cc8070a01fc80dbb270f8001b1e1e460005a0058d6472636a3f094e8c003df18c0039004c401b10089402a5dc1c0039013d40c990346411f5dc38006a0970c90c0035) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_1 : ¬ Occurs false (bitsOf 3062288) :=
  fun h => h.chain 6 16 0 11 3 5 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_1_0 s0_1_11

private theorem s0_2_11 : Secured false (bitsOf 3111440) (turn false (bitsOf 3111440) 11) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s0_2_0 : Secured false (bitsOf 3111440) (turn false (bitsOf 3111440) 0) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_2 : ¬ Occurs false (bitsOf 3111440) :=
  fun h => h.chain 0 1 11 0 5 5 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_2_11 s0_2_0

private theorem s0_3_10 : Secured false (bitsOf 3180048) (turn false (bitsOf 3180048) 10) :=
  ⟨.block (n:=15) (q:=0x4d0f081f2a7e29f1a1e8a3000f400c100506ca7000e40241c31bb0002dde9c00399c80016cd67dd80016d38000b6981dec3ce8001680162009a80543100002d013c784000a77cfe81c443cf9e116ec000b6d671e000b400a1006263c38007a01468062201c88081b9c1ee14a1f4c630000b400a19d00016cd07a996033a0005a00508022a00ccc86dd80016e98c60001680143607c687a28c003d00304013d843d508447770002d002c401250068404f5f21c0039024d409a502894172df21f7e7d318c0002d00286720005b4e7dd80016d38000b6981dec3ce8001680162009a805330f0002d013a6727b49e6c1d4c3ee5770002d002840125006a4022988071e26d3eec000b74c664000b400a19a0e001e8043a01488062a0302e580014c787a73eec000b6f469c3000f400b19d800168042b953f14fc134518007a005880263653800720118c3c3840e001e80183c000053bc1fd87713f693ebef760005bbb380073542f61e74000b400b10049402d5840e001e807b2022c809b205d4dc078c490e19ef4654000b400a1c99c0039006863c3cf0a51258eee0005a00588024a00cc8043bbb698c60001680143510e9438007a0060d81e981da4ce80016801420092803430879e9208f760005bcd18007200988034a011080cd3b838007205d481832064c849eb161c20e001c80173105a1c0434f0a0e4e1f34f4cb4e18007a0058cd07000f401b5008e402bd00cf7783fb0ee27a81da4fafbf28002900396a8706ce8001680142008a8056b081c003d00ee40439012e408adb20f3c38a9e48538f4a450005a004ee340014803032627a1ef4dd80016f346001c8024200d280432022aee0e001c80aaa02ea80caa07dcc307461dc9e1679aac6c8bdadd80016efc00148021a00be803da012efc1110f227c68c0039ba8c0039004e401bd008b40551b01c00390193406cd01d3417bddc3c39603e49c27fb0ee279d1d225c5d11b001e7767000e4016d007861038007a0172806ca01f0808a3721f39fe0b0a6e6f5d233a0005a00508022200c2cdce001c804ea0172e30e001c807c20230812f204f4f70ee9ec8c0031823000c40121006740c49) (by decide +kernel),
   .block (n:=15) (q:=0x143) (by decide +kernel)⟩
private theorem s0_3_1 : Secured false (bitsOf 3180048) (turn false (bitsOf 3180048) 1) :=
  ⟨.block (n:=15) (q:=0x143) (by decide +kernel),
   .block (n:=15) (q:=0x4d0f081f2a7e29f1a1e8a3000f400c100506ca7000e40241c31bb0002dde9c00399c80016cd67dd80016d38000b6981dec3ce8001680162009a80543100002d013c784000a77cfe81c443cf9e116ec000b6d671e000b400a1006263c38007a01468062201c88081b9c1ee14a1f4c630000b400a19d00016cd07a996033a0005a00508022a00ccc86dd80016e98c60001680143607c687a28c003d00304013d843d508447770002d002c401250068404f5f21c0039024d409a502894172df21f7e7d318c0002d00286720005b4e7dd80016d38000b6981dec3ce8001680162009a805330f0002d013a6727b49e6c1d4c3ee5770002d002840125006a4022988071e26d3eec000b74c664000b400a19a0e001e8043a01488062a0302e580014c787a73eec000b6f469c3000f400b19d800168042b953f14fc134518007a005880263653800720118c3c3840e001e80183c000053bc1fd87713f693ebef760005bbb380073542f61e74000b400b10049402d5840e001e807b2022c809b205d4dc078c490e19ef4654000b400a1c99c0039006863c3cf0a51258eee0005a00588024a00cc8043bbb698c60001680143510e9438007a0060d81e981da4ce80016801420092803430879e9208f760005bcd18007200988034a011080cd3b838007205d481832064c849eb161c20e001c80173105a1c0434f0a0e4e1f34f4cb4e18007a0058cd07000f401b5008e402bd00cf7783fb0ee27a81da4fafbf28002900396a8706ce8001680142008a8056b081c003d00ee40439012e408adb20f3c38a9e48538f4a450005a004ee340014803032627a1ef4dd80016f346001c8024200d280432022aee0e001c80aaa02ea80caa07dcc307461dc9e1679aac6c8bdadd80016efc00148021a00be803da012efc1110f227c68c0039ba8c0039004e401bd008b40551b01c00390193406cd01d3417bddc3c39603e49c27fb0ee279d1d225c5d11b001e7767000e4016d007861038007a0172806ca01f0808a3721f39fe0b0a6e6f5d233a0005a00508022200c2cdce001c804ea0172e30e001c807c20230812f204f4f70ee9ec8c0031823000c40121006740c49) (by decide +kernel)⟩
private theorem forbid0_3 : ¬ Occurs false (bitsOf 3180048) :=
  fun h => h.chain 0 1 10 1 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_3_10 s0_3_1

private theorem forbid0_4 : ¬ Occurs false (bitsOf 3845648) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=13716476) (by rw [e];decide +kernel)

private theorem s0_5_6 : Secured false (bitsOf 3894800) (turn false (bitsOf 3894800) 6) :=
  ⟨.block (n:=15) (q:=0x3) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_5 : ¬ Occurs false (bitsOf 3894800) :=
  fun h => h.chain 0 7 6 6 4 3 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_5_6 s0_5_6

private theorem s0_6_6 : Secured false (bitsOf 4021776) (turn false (bitsOf 4021776) 6) :=
  ⟨.block (n:=15) (q:=0x3) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s0_6_5 : Secured false (bitsOf 4021776) (turn false (bitsOf 4021776) 5) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x3) (by decide +kernel)⟩
private theorem forbid0_6 : ¬ Occurs false (bitsOf 4021776) :=
  fun h => h.chain 0 6 6 5 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_6_6 s0_6_5

private theorem forbid0_7 : ¬ Occurs false (bitsOf 2662672) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=31372711) (by rw [e];decide +kernel)

private theorem forbid0_8 : ¬ Occurs false (bitsOf 2793744) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15087079) (by rw [e];decide +kernel)

private theorem forbid0_9 : ¬ Occurs false (bitsOf 2990352) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=30790585) (by rw [e];decide +kernel)

private theorem forbid0_10 : ¬ Occurs false (bitsOf 2655504) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=13142009) (by rw [e];decide +kernel)

private theorem forbid0_11 : ¬ Occurs false (bitsOf 2262288) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=13103289) (by rw [e];decide +kernel)

private theorem forbid0_12 : ¬ Occurs false (bitsOf 2639120) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=29459939) (by rw [e];decide +kernel)

private theorem s0_13_6 : Secured false (bitsOf 3895440) (turn false (bitsOf 3895440) 6) :=
  ⟨.block (n:=15) (q:=0x83) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s0_13_8 : Secured false (bitsOf 3895440) (turn false (bitsOf 3895440) 8) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x83) (by decide +kernel)⟩
private theorem forbid0_13 : ¬ Occurs false (bitsOf 3895440) :=
  fun h => h.chain 0 9 6 8 5 4 3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_13_6 s0_13_8

private theorem forbid0_14 : ¬ Occurs false (bitsOf 2393232) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=37520386) (by rw [e];decide +kernel)

private theorem forbid0_15 : ¬ Occurs false (bitsOf 3900560) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=23309882) (by rw [e];decide +kernel)

private theorem s0_16_2 : Secured false (bitsOf 3913808) (turn false (bitsOf 3913808) 2) :=
  ⟨.block (n:=15) (q:=0x581ee4388877b1ea474f0f8c688000b400a10049401a500897e4000a7d08f0fc93ddc9a4001680143350c003d00696727000e402a900c67d8f21c0039f70f063ef8eee6c0000b400a19a000168032b081c003d00a640319010240ac9a60c0039b67c61e169cb2af3a150005bb9000520086d9c0014803da012eee8002500ce62ce001a8086a0256ef0c0035044e76077a1c40b41278002de78c0039d08c0039b98c0039008862e3000e7a46001add8c003501036f8c0031c460016ee1c0035017d40671) (by decide +kernel),
   .block (n:=15) (q:=0x483) (by decide +kernel)⟩
private theorem s0_16_11 : Secured false (bitsOf 3913808) (turn false (bitsOf 3913808) 11) :=
  ⟨.block (n:=15) (q:=0x483) (by decide +kernel),
   .block (n:=15) (q:=0x581ee4388877b1ea474f0f8c688000b400a10049401a500897e4000a7d08f0fc93ddc9a4001680143350c003d00696727000e402a900c67d8f21c0039f70f063ef8eee6c0000b400a19a000168032b081c003d00a640319010240ac9a60c0039b67c61e169cb2af3a150005bb9000520086d9c0014803da012eee8002500ce62ce001a8086a0256ef0c0035044e76077a1c40b41278002de78c0039d08c0039b98c0039008862e3000e7a46001add8c003501036f8c0031c460016ee1c0035017d40671) (by decide +kernel)⟩
private theorem forbid0_16 : ¬ Occurs false (bitsOf 3913808) :=
  fun h => h.chain 7 1 2 11 5 4 3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_16_2 s0_16_11

private theorem s0_17_3 : Secured false (bitsOf 2667600) (turn false (bitsOf 2667600) 3) :=
  ⟨.block (n:=15) (q:=0x203) (by decide +kernel),
   .block (n:=15) (q:=0x203) (by decide +kernel)⟩
private theorem forbid0_17 : ¬ Occurs false (bitsOf 2667600) :=
  fun h => h.chain 0 2 3 3 4 3 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_17_3 s0_17_3

private theorem s0_18_3 : Secured false (bitsOf 2718288) (turn false (bitsOf 2718288) 3) :=
  ⟨.block (n:=15) (q:=0x1c3) (by decide +kernel),
   .block (n:=15) (q:=0x1c3) (by decide +kernel)⟩
private theorem forbid0_18 : ¬ Occurs false (bitsOf 2718288) :=
  fun h => h.chain 0 2 3 3 4 3 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_18_3 s0_18_3

private theorem s0_19_0 : Secured false (bitsOf 3189072) (turn false (bitsOf 3189072) 0) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_19 : ¬ Occurs false (bitsOf 3189072) :=
  fun h => h.chain 0 17 0 0 5 5 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_19_0 s0_19_0

private theorem s0_21_6 : Secured false (bitsOf 3900752) (turn false (bitsOf 3900752) 6) :=
  ⟨.block (n:=15) (q:=0xb0) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_21 : ¬ Occurs false (bitsOf 3900752) :=
  fun h => h.chain 0 1 6 6 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_21_6 s0_21_6

private theorem s0_22_11 : Secured false (bitsOf 3785424) (turn false (bitsOf 3785424) 11) :=
  ⟨.block (n:=15) (q:=0x3) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_22 : ¬ Occurs false (bitsOf 3785424) :=
  fun h => h.chain 2 17 11 11 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_22_11 s0_22_11

private theorem s0_23_16 : Secured false (bitsOf 3693264) (turn false (bitsOf 3693264) 16) :=
  ⟨.block (n:=15) (q:=0x3) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_23 : ¬ Occurs false (bitsOf 3693264) :=
  fun h => h.chain 0 1 16 16 5 5 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_23_16 s0_23_16

private theorem s0_24_8 : Secured false (bitsOf 3048912) (turn false (bitsOf 3048912) 8) :=
  ⟨.block (n:=15) (q:=0x4407c44e8e09fa01cb803436003c801fa00bec843000f63c5287cc9a60002d00287823e29790002d00284012100a3403019c9e40724fa40f4c0005a0058cd07000f401b5008a402a9022b7243000e718f21ea0630c700016801438f3800733d370634000b6f4674000b400a10062401fd8486001e808bb607b68f707dc6001cf246001ce6c6001c8035b3f18007201568065204268117bec1cdcf673cd8dc18d0002da50e001e8024a00cc80432014cf080014e30e001ce41113dc4f3b0f70634000b6f4674000b400a100624020da09c003900c37707000e4040d011f408cd06ed6107cb3707859e1466cfb83540005bcb3800720090c787000f4022500a64031900e66c07000e6c8e33d0cf250e943e903d30001680163523a01de4000b400b10049402a100c96267000e40425c61c0039014840591029840ae1bcfe8c002d852d08f0fb837a0005b6029f38007a0058ce43000f4021dc78e94644b446001e801620092ee0de80016d287000f698544000b400a10083403f99207342a0760ce8001680142008a80313081c003d00a47e43871383827b09cd983560038801ca00b2d48f2b968b0ac0071003866838007a00ec807f20236809dbba434f2639a7bc0762a00ab001d400f9ce9c0039007e61038007a0178806e201f08262b6a78a9e1e1c90a71a40ec4c4556003a801f3b831a0005b4a1c003d0049402d900d3403d1e538006a0266d80e001c80b920cca8340a0d76c21c0035) (by decide +kernel),
   .block (n:=15) (q:=0x39079648cca9f8a7b098e0002d002840121006861618007b4f3447a4e001c8015b3c0002d9006001ec78ca8f9e1eec000b7863000e40131006c40225012161a78499d3f34f8d0f680005a0058802631e1c003d008d402a900ca40ad5b30c0039f72727b49e6a6bcdd80016d287000f4012500664021900a661e594d180016efce001ccd83000f668421f605e0000b400a100474019100df7c87000e40471c80c0039c6210f411d94d180016f2c6001ce746001cdbc6001c804431318007201908073a02068192bc01c2cf3b3c7ce59f4471e000b400a19a0e001e8034a010c80532018ce500014d80e001cd89ca78a9e201c989b5a30002dde9c00399a0e001e8034a010c8053a018ee30e001c808320244812b21120ee1ed0c61f7cfe65bcf9f3d483bc98e0002d002840125006961038007a01548063201ca8082b34380073365b9f9cff41c3ce09f44753c8e6c0075003a7227000e63c38007a0136805c201b0807bb60380072026c80a92054a81623b47663e11f913d1e647cd3f1c6001c801736b18007200dc8047201548064b0a3000d4041dfc60016c58734649341fa45927000f69e18007a009aeec7a22cf18007a0058f48bd00016d84c7000168014200c4806033a0ea0580da0001680142008ac787000f4021d87871e3327e91e09791b001d69438007a00b6803da0130805cbf2484e09f44737558d800e20072e44e001c803cb3d3a472dec8d800e3903680005a00508039b1e1c003d00b1405650175410ade53c54f0f26e748b14060d800eb903680005a0050803a3bd3e88ecc001680143341c003d006940431012940525c61c003901884178505fd41875ec1ce9081fac68c000b6a80005bbb3d80da00016801420090c8c3000f40301b18f223a51d631c0005a00508022a00caf58d180016e88c90001680143341c003d9a93a0002d0028402f5015461c1f58d180016e88c900016801433d0002d9a16327938007bbf38007200988034a01f4f90e001c809dbc61f912132a7aa9d631c0005a00508022a00caceceb1f5180073943680005a00508032b1e1c003d00a3404dd0153405cdce0f84f0f2e27c6ac64e6000b776000a40111006040201f21c003900bd4037100fc4189d893dc9f750b59d956e5e7638000b4009d00434017d9c800290097402cd00ce403b59a1c0039012c41e0507a043c8d) (by decide +kernel)⟩
private theorem s0_24_9 : Secured false (bitsOf 3048912) (turn false (bitsOf 3048912) 9) :=
  ⟨.block (n:=15) (q:=0x39079648cca9f8a7b098e0002d002840121006861618007b4f3447a4e001c8015b3c0002d9006001ec78ca8f9e1eec000b7863000e40131006c40225012161a78499d3f34f8d0f680005a0058802631e1c003d008d402a900ca40ad5b30c0039f72727b49e6a6bcdd80016d287000f4012500664021900a661e594d180016efce001ccd83000f668421f605e0000b400a100474019100df7c87000e40471c80c0039c6210f411d94d180016f2c6001ce746001cdbc6001c804431318007201908073a02068192bc01c2cf3b3c7ce59f4471e000b400a19a0e001e8034a010c80532018ce500014d80e001cd89ca78a9e201c989b5a30002dde9c00399a0e001e8034a010c8053a018ee30e001c808320244812b21120ee1ed0c61f7cfe65bcf9f3d483bc98e0002d002840125006961038007a01548063201ca8082b34380073365b9f9cff41c3ce09f44753c8e6c0075003a7227000e63c38007a0136805c201b0807bb60380072026c80a92054a81623b47663e11f913d1e647cd3f1c6001c801736b18007200dc8047201548064b0a3000d4041dfc60016c58734649341fa45927000f69e18007a009aeec7a22cf18007a0058f48bd00016d84c7000168014200c4806033a0ea0580da0001680142008ac787000f4021d87871e3327e91e09791b001d69438007a00b6803da0130805cbf2484e09f44737558d800e20072e44e001c803cb3d3a472dec8d800e3903680005a00508039b1e1c003d00b1405650175410ade53c54f0f26e748b14060d800eb903680005a0050803a3bd3e88ecc001680143341c003d006940431012940525c61c003901884178505fd41875ec1ce9081fac68c000b6a80005bbb3d80da00016801420090c8c3000f40301b18f223a51d631c0005a00508022a00caf58d180016e88c90001680143341c003d9a93a0002d0028402f5015461c1f58d180016e88c900016801433d0002d9a16327938007bbf38007200988034a01f4f90e001c809dbc61f912132a7aa9d631c0005a00508022a00caceceb1f5180073943680005a00508032b1e1c003d00a3404dd0153405cdce0f84f0f2e27c6ac64e6000b776000a40111006040201f21c003900bd4037100fc4189d893dc9f750b59d956e5e7638000b4009d00434017d9c800290097402cd00ce403b59a1c0039012c41e0507a043c8d) (by decide +kernel),
   .block (n:=15) (q:=0x4407c44e8e09fa01cb803436003c801fa00bec843000f63c5287cc9a60002d00287823e29790002d00284012100a3403019c9e40724fa40f4c0005a0058cd07000f401b5008a402a9022b7243000e718f21ea0630c700016801438f3800733d370634000b6f4674000b400a10062401fd8486001e808bb607b68f707dc6001cf246001ce6c6001c8035b3f18007201568065204268117bec1cdcf673cd8dc18d0002da50e001e8024a00cc80432014cf080014e30e001ce41113dc4f3b0f70634000b6f4674000b400a100624020da09c003900c37707000e4040d011f408cd06ed6107cb3707859e1466cfb83540005bcb3800720090c787000f4022500a64031900e66c07000e6c8e33d0cf250e943e903d30001680163523a01de4000b400b10049402a100c96267000e40425c61c0039014840591029840ae1bcfe8c002d852d08f0fb837a0005b6029f38007a0058ce43000f4021dc78e94644b446001e801620092ee0de80016d287000f698544000b400a10083403f99207342a0760ce8001680142008a80313081c003d00a47e43871383827b09cd983560038801ca00b2d48f2b968b0ac0071003866838007a00ec807f20236809dbba434f2639a7bc0762a00ab001d400f9ce9c0039007e61038007a0178806e201f08262b6a78a9e1e1c90a71a40ec4c4556003a801f3b831a0005b4a1c003d0049402d900d3403d1e538006a0266d80e001c80b920cca8340a0d76c21c0035) (by decide +kernel)⟩
private theorem forbid0_24 : ¬ Occurs false (bitsOf 3048912) :=
  fun h => h.chain 3 5 8 9 4 5 3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_24_8 s0_24_9

private theorem s0_25_1 : Secured false (bitsOf 3900880) (turn false (bitsOf 3900880) 1) :=
  ⟨.block (n:=15) (q:=0x2c3) (by decide +kernel),
   .block (n:=15) (q:=0x183) (by decide +kernel)⟩
private theorem s0_25_16 : Secured false (bitsOf 3900880) (turn false (bitsOf 3900880) 16) :=
  ⟨.block (n:=15) (q:=0x183) (by decide +kernel),
   .block (n:=15) (q:=0x2c3) (by decide +kernel)⟩
private theorem forbid0_25 : ¬ Occurs false (bitsOf 3900880) :=
  fun h => h.chain 0 12 1 16 5 3 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_25_1 s0_25_16

private theorem s0_26_15 : Secured false (bitsOf 3061200) (turn false (bitsOf 3061200) 15) :=
  ⟨.block (n:=15) (q:=0x243) (by decide +kernel),
   .block (n:=15) (q:=0x483) (by decide +kernel)⟩
private theorem s0_26_13 : Secured false (bitsOf 3061200) (turn false (bitsOf 3061200) 13) :=
  ⟨.block (n:=15) (q:=0x483) (by decide +kernel),
   .block (n:=15) (q:=0x243) (by decide +kernel)⟩
private theorem forbid0_26 : ¬ Occurs false (bitsOf 3061200) :=
  fun h => h.chain 20 3 15 13 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_26_15 s0_26_13

private theorem forbid0_27 : ¬ Occurs false (bitsOf 3694032) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=14474244) (by rw [e];decide +kernel)

private theorem s0_28_6 : Secured false (bitsOf 3093456) (turn false (bitsOf 3093456) 6) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s0_28_0 : Secured false (bitsOf 3093456) (turn false (bitsOf 3093456) 0) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid0_28 : ¬ Occurs false (bitsOf 3093456) :=
  fun h => h.chain 0 1 6 0 5 5 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_28_6 s0_28_0

private theorem forbid0_29 : ¬ Occurs false (bitsOf 3824688) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=39596836) (by rw [e];decide +kernel)

private theorem forbid0_31 : ¬ Occurs false (bitsOf 3900976) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15039377) (by rw [e];decide +kernel)

private theorem s0_32_9 : Secured false (bitsOf 3819888) (turn false (bitsOf 3819888) 9) :=
  ⟨.block (n:=15) (q:=0x383) (by decide +kernel),
   .block (n:=15) (q:=0xc3) (by decide +kernel)⟩
private theorem forbid0_32 : ¬ Occurs false (bitsOf 3819888) :=
  fun h => h.chain 5 19 9 9 4 5 3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_32_9 s0_32_9

private theorem s0_33_9 : Secured false (bitsOf 3847536) (turn false (bitsOf 3847536) 9) :=
  ⟨.block (n:=15) (q:=0x183) (by decide +kernel),
   .block (n:=15) (q:=0xc3) (by decide +kernel)⟩
private theorem s0_33_19 : Secured false (bitsOf 3847536) (turn false (bitsOf 3847536) 19) :=
  ⟨.block (n:=15) (q:=0xc3) (by decide +kernel),
   .block (n:=15) (q:=0x183) (by decide +kernel)⟩
private theorem forbid0_33 : ¬ Occurs false (bitsOf 3847536) :=
  fun h => h.chain 6 15 9 19 7 3 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_33_9 s0_33_19

private theorem s0_35_11 : Secured false (bitsOf 3913584) (turn false (bitsOf 3913584) 11) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x243) (by decide +kernel)⟩
private theorem forbid0_35 : ¬ Occurs false (bitsOf 3913584) :=
  fun h => h.chain 5 4 11 11 4 3 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_35_11 s0_35_11

private theorem s0_36_16 : Secured false (bitsOf 3848328) (turn false (bitsOf 3848328) 16) :=
  ⟨.block (n:=15) (q:=0x343) (by decide +kernel),
   .block (n:=15) (q:=0x283) (by decide +kernel)⟩
private theorem s0_36_19 : Secured false (bitsOf 3848328) (turn false (bitsOf 3848328) 19) :=
  ⟨.block (n:=15) (q:=0x283) (by decide +kernel),
   .block (n:=15) (q:=0x343) (by decide +kernel)⟩
private theorem forbid0_36 : ¬ Occurs false (bitsOf 3848328) :=
  fun h => h.chain 8 1 16 19 4 5 3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_36_16 s0_36_19

private theorem s0_37_5 : Secured false (bitsOf 3913864) (turn false (bitsOf 3913864) 5) :=
  ⟨.block (n:=15) (q:=0x1ec3cb24669c7d51f1cb100016801420090803434b1800731d180073de3000d403919318006b9460018ee3000b40569dc3cb870e7c63c87889341ea677cca4001680142008aef8dc80016efce001ccec000b4019500dd403e9e738006a027280aab3800052032080d82039ed821079e3187e021a7b69e68778dc80016ee400148022200c2c703000f4028900c240379e33f91634e0dfa1b7b400148013a00868030335000520130805a3b418007201e68101a043ee987272fe6e4000b79a3000e73e3000e401a1a18c00398a8c0039e718006a01c8c58c0035ba3000c6603000e4058503b240f35) (by decide +kernel),
   .block (n:=15) (q:=0xc3) (by decide +kernel)⟩
private theorem forbid0_37 : ¬ Occurs false (bitsOf 3913864) :=
  fun h => h.chain 6 14 5 5 4 4 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_37_5 s0_37_5

private theorem s0_38_4 : Secured false (bitsOf 2376840) (turn false (bitsOf 2376840) 4) :=
  ⟨.block (n:=15) (q:=0x843d921079b224f727f50e184d07a591e42015eb0000b400ed00586c67000e4026500b67707000e403d90115404d101506f3ea3000b400a101aa40715) (by decide +kernel),
   .block (n:=15) (q:=0x420f70f081c2acd094dd8d6eddf3d2000a4009d00436ca000a401ed009778400128067201d2dd380062024480a13b8e68931f78fc8b18e766fc7cd380072005c8025b3518007201168053b823000d403950104404819d0ec0dc1fe88f0f3c37a7be98b7f7360038801ca00b2803b343380072016e8069b667000d40449012e6107000e405b902bd410c1) (by decide +kernel)⟩
private theorem s0_38_5 : Secured false (bitsOf 2376840) (turn false (bitsOf 2376840) 5) :=
  ⟨.block (n:=15) (q:=0x420f70f081c2acd094dd8d6eddf3d2000a4009d00436ca000a401ed009778400128067201d2dd380062024480a13b8e68931f78fc8b18e766fc7cd380072005c8025b3518007201168053b823000d403950104404819d0ec0dc1fe88f0f3c37a7be98b7f7360038801ca00b2803b343380072016e8069b667000d40449012e6107000e405b902bd410c1) (by decide +kernel),
   .block (n:=15) (q:=0x843d921079b224f727f50e184d07a591e42015eb0000b400ed00586c67000e4026500b67707000e403d90115404d101506f3ea3000b400a101aa40715) (by decide +kernel)⟩
private theorem forbid0_38 : ¬ Occurs false (bitsOf 2376840) :=
  fun h => h.chain 0 2 4 5 3 2 7 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_38_4 s0_38_5

private theorem forbid0_39 : ¬ Occurs false (bitsOf 3705480) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=30744562) (by rw [e];decide +kernel)

private theorem s0_40_12 : Secured false (bitsOf 3845000) (turn false (bitsOf 3845000) 12) :=
  ⟨.block (n:=15) (q:=0x3c3) (by decide +kernel),
   .block (n:=15) (q:=0x183) (by decide +kernel)⟩
private theorem forbid0_40 : ¬ Occurs false (bitsOf 3845000) :=
  fun h => h.chain 9 15 12 12 7 3 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_40_12 s0_40_12

private theorem forbid0_41 : ¬ Occurs false (bitsOf 3859016) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15132129) (by rw [e];decide +kernel)

private theorem s0_42_11 : Secured false (bitsOf 3029544) (turn false (bitsOf 3029544) 11) :=
  ⟨.block (n:=15) (q:=0x403) (by decide +kernel),
   .block (n:=15) (q:=0x343) (by decide +kernel)⟩
private theorem s0_42_0 : Secured false (bitsOf 3029544) (turn false (bitsOf 3029544) 0) :=
  ⟨.block (n:=15) (q:=0x343) (by decide +kernel),
   .block (n:=15) (q:=0x403) (by decide +kernel)⟩
private theorem forbid0_42 : ¬ Occurs false (bitsOf 3029544) :=
  fun h => h.chain 21 13 11 0 7 3 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_42_11 s0_42_0

private theorem s0_43_5 : Secured false (bitsOf 3229224) (turn false (bitsOf 3229224) 5) :=
  ⟨.block (n:=15) (q:=0x421e189a1e1cff04207a61d22170005a0050e340014d94e001c8040a0144f39c0035ca0c003900fd40471013c770e001aee3bce0016f20c0035004740741) (by decide +kernel),
   .block (n:=15) (q:=0x283) (by decide +kernel)⟩
private theorem forbid0_43 : ¬ Occurs false (bitsOf 3229224) :=
  fun h => h.chain 6 2 5 5 3 2 7 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_43_5 s0_43_5

private theorem s0_44_14 : Secured false (bitsOf 3812904) (turn false (bitsOf 3812904) 14) :=
  ⟨.block (n:=15) (q:=0x143) (by decide +kernel),
   .block (n:=15) (q:=0x203) (by decide +kernel)⟩
private theorem s0_44_19 : Secured false (bitsOf 3812904) (turn false (bitsOf 3812904) 19) :=
  ⟨.block (n:=15) (q:=0x203) (by decide +kernel),
   .block (n:=15) (q:=0x143) (by decide +kernel)⟩
private theorem forbid0_44 : ¬ Occurs false (bitsOf 3812904) :=
  fun h => h.chain 4 2 14 19 5 3 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_44_14 s0_44_19

private theorem s0_45_9 : Secured false (bitsOf 2704680) (turn false (bitsOf 2704680) 9) :=
  ⟨.block (n:=15) (q:=0xc3) (by decide +kernel),
   .block (n:=15) (q:=0x9a1e103d94f953f3c9233d9ec0079a680016802c200f0804c3f0000534a1f9e6807000f400b19d00016f3cd180016d4c000b66838007a00ccc44000b7c87000e4047ddd38001a003ef007b83800730f3c78ab9cf2c518007a0058e7ce001c8034b0d0c003d00a777c000a4038d012340db1e2274704fcf25c0149b001e400ed005b79e68c000b6a40005b341c003d006663e70003400819c9f327b01dede89b001d69e18007a00b6c84000b4026100b8407b1921933f0cfcf2c60005a00508024200d0f3cd180016ef4e001ccf0000b63c38007a010cfd00014ee0e001c80acb8e700034007dca0f187000e784f0828073ccd40016f3cedc00168014200c4dc4e001c804fbee18007201b8e480014808ba02ae8286b083da0760380073667f2252554e79628c003d002c79e4da3000f79e640000b400a1006640305a19c003900fe7843000e404e9b3000290175406d501d5610d23ba7000c400a9e618006a00caf80e68cd3e4929913f04fcf3230005a00508024200d0d94f953f3cae5384d800eb4a1c003d005b401ed009b404c9840f3437a3dd9c0039002e6480005a00d0ce4f8d5809cc0016eec0014802231e1c003d008140285013c40a718b38006a05aec486001c8189b607000d40d45) (by decide +kernel)⟩
private theorem s0_45_7 : Secured false (bitsOf 2704680) (turn false (bitsOf 2704680) 7) :=
  ⟨.block (n:=15) (q:=0x9a1e103d94f953f3c9233d9ec0079a680016802c200f0804c3f0000534a1f9e6807000f400b19d00016f3cd180016d4c000b66838007a00ccc44000b7c87000e4047ddd38001a003ef007b83800730f3c78ab9cf2c518007a0058e7ce001c8034b0d0c003d00a777c000a4038d012340db1e2274704fcf25c0149b001e400ed005b79e68c000b6a40005b341c003d006663e70003400819c9f327b01dede89b001d69e18007a00b6c84000b4026100b8407b1921933f0cfcf2c60005a00508024200d0f3cd180016ef4e001ccf0000b63c38007a010cfd00014ee0e001c80acb8e700034007dca0f187000e784f0828073ccd40016f3cedc00168014200c4dc4e001c804fbee18007201b8e480014808ba02ae8286b083da0760380073667f2252554e79628c003d002c79e4da3000f79e640000b400a1006640305a19c003900fe7843000e404e9b3000290175406d501d5610d23ba7000c400a9e618006a00caf80e68cd3e4929913f04fcf3230005a00508024200d0d94f953f3cae5384d800eb4a1c003d005b401ed009b404c9840f3437a3dd9c0039002e6480005a00d0ce4f8d5809cc0016eec0014802231e1c003d008140285013c40a718b38006a05aec486001c8189b607000d40d45) (by decide +kernel),
   .block (n:=15) (q:=0xc3) (by decide +kernel)⟩
private theorem forbid0_45 : ¬ Occurs false (bitsOf 2704680) :=
  fun h => h.chain 9 2 9 7 5 2 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_45_9 s0_45_7

private theorem forbid0_46 : ¬ Occurs false (bitsOf 2714920) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=14374361) (by rw [e];decide +kernel)

private theorem forbid0_47 : ¬ Occurs false (bitsOf 3717352) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15156596) (by rw [e];decide +kernel)

private theorem s0_48_6 : Secured false (bitsOf 3720984) (turn false (bitsOf 3720984) 6) :=
  ⟨.block (n:=15) (q:=0x3) (by decide +kernel),
   .block (n:=15) (q:=0x2c0fd43860e2cf0e0e160005b090e1038007a0060c489f16a3820005be93e8c000b400ad00656943f3f375eed20005a0074f0ce080016d44000b4011500b2405198f0f793240005be73f68000b400ad9e80016804131eb820005bc138007391380073250002d0085404e902af7c87889341ea6654d18001680142008ae44c900016efce001ccec000b4019500dd403e9a50fca39e8d236003a801d39538007365380073660ec60005bb03270005a0050db8cb00016e54d1800168014200c4d287b49ca8c91b001d400e9d00f278002da8800168024a016c80d13f20005204d681cba0db0cd000148389a0e6683a933a7a93d3c803e69e41f5e9b907d7a6c0079004e6680005a0116805620198f987e4380072005cc84a7d6c0002de09c0039c89c0039006861c0005b4d3847b4e001c8015b3a0002de21660002de116a0002d002867c0005a00fec48000b4044d840f633b20005b500002daa16bb460005a00508022b4a1f2c604000b400a19f80016803320228d44e51398c003d002c6943da03bb0001680162009ae52b300016da8a54e001e801635526b3e8c000b400b10049403058586001e80ce205c6825e3901c54f4d35e546000b400a19d00016d5cf060c0dcd67000f400f9bc1820002dcc5a30002d00284018900cf6683d58cc1a30002d0028401159a5950002da69f350005a0056cf8000b4020900fa4093ddc00029028b40aad08b366c39a1c0039002e724e13fa07713d2194e6f2e0005b510002dbc1486539b001d77c68c000b400a10074403758400016808d2027480acb8e1e30e001c80173ea4f4f200f9a7df120faf4d800f20076cd0000b401e10099402e5f30fc87000e400b9909993d303df1600002d00284012500696727000e69a6f8a6d328d800ea0074e54e001cd94e001cc38000b402d1e20002901886d8000a40b2db01e165acf360e4b1f54000b6940005a0092803520114c2ce001cfc11e1e4d3f54000b7827000e7227000e401b1c987d50002dcb9d50002d002871a1f54000b6a60005a0092c843000f40389018140675f21e9a760ea80016801439538007365380073341fb0754000b77e7000e40121928001680432023af18001480aca07c2d81ec2c7b7a865a30002d00284011100606401ef4fc3180073340002d004b401b100fa7c8788078f3e846001cc78000b4012d006c40231909993d303ef6ec0dd80000b400e9005b401ed9c9c0039871341f1a1f08000b6a80005a0092ef4f923350005a0050cdc3000f401a500e540409f92c0fca3b30005a0050d287cb1760002d002840125c85c60002de09c0039c89c0039006861618007a027a80aca066ed986001c82902126686ebbc03ba7c63000c610000a40119006545dbd) (by decide +kernel)⟩
private theorem forbid0_48 : ¬ Occurs false (bitsOf 3720984) :=
  fun h => h.chain 0 6 6 6 4 4 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_48_6 s0_48_6

private theorem s0_49_6 : Secured false (bitsOf 2696484) (turn false (bitsOf 2696484) 6) :=
  ⟨.block (n:=15) (q:=0x83) (by decide +kernel),
   .block (n:=15) (q:=0x1083f90f693cec3c89bb0002da506001e8024a00d4ce4e001c805534a1f205ac000b400a1c89c00399100016c943a50fc034f18007a0058cd03000f401b9008f7e4000a4050dca00029cd0fc87be1bb0002ddc80029c79c00399e9913760005b4a0c003d004940199a19c003900fc7703000e404f1015c71cc61c00398f0fc53df03d3c6001e801839538007200e0c34000b6103c98e4dc545eec000b7767000e7226ec000b69438007a0092805aa01a48079be81fa0001480153341f5263c000b7867000e401219180016c7879e1913760005bb51f0c0005a0058803320106805230a0e140005a0058ee0e001c80cd2073681eba0f24ee0f933c7a7c780016d54000b401259100016c943a50fbf34f18007a0058cd03000f401b9008f7e0000a4050d869e1e1cd07a658f0002de69c0039004863c18007a01148055b0921038007b4f32069e3000f400b1a50f7734818007a00588026b360e6c0005a0058d94dd80016e40c080016801434c0e980005a0058c787000f4030501b9407dd02d46d0000a6dc3dc1f1af4b1e0005bbb000520086d8ce001cc98e08fde3d6c00168015b340c003d006c402258a9c0039013a7183000e405e9019a6c4b01c0039f72d279d8797b760005b4a0c003d0049401a99c9c003900aa7c87879653760005bbf3800738f3800737b3760005b530002d9a0e001e8033201c0807ea023aef07bc000520054c34cb9ea21e5cbf00016801420092d9ce001c8044b081e4a5ecdd80016d50000b71a2a3af760005b4a1c003d005a402c500ce403bdf40fd0000a400a9c61c0039020341119048242a959e3809d9e4a1d287a5da78c003d002c66818007a00dc8047be4380072019ef187081ea27654482fca000a400e5aa1c1ac018007a00588024b7138007201a2f906001c808920264d80e001c8127b421e30f373e3dbd432f58002900274010db080029007b61e6547c31ef4e001c801731e0c003d006f40231e738006a02b0d806001c80cc20370ee1c003504547893a649c27840f392c64b8b6036003ceece001c802db713800720130f906001c806ca01f0ee0f0d26e58c85c0016eec001480223633800720102c54e001c805f38c18007201fc81123603f090b2c6dfba47b400148013b910005200be803db0b3800720170dc9c003500f36683000e404cd0385751e31dd3800620054ee0c0035006641061) (by decide +kernel)⟩
private theorem s0_49_4 : Secured false (bitsOf 2696484) (turn false (bitsOf 2696484) 4) :=
  ⟨.block (n:=15) (q:=0x1083f90f693cec3c89bb0002da506001e8024a00d4ce4e001c805534a1f205ac000b400a1c89c00399100016c943a50fc034f18007a0058cd03000f401b9008f7e4000a4050dca00029cd0fc87be1bb0002ddc80029c79c00399e9913760005b4a0c003d004940199a19c003900fc7703000e404f1015c71cc61c00398f0fc53df03d3c6001e801839538007200e0c34000b6103c98e4dc545eec000b7767000e7226ec000b69438007a0092805aa01a48079be81fa0001480153341f5263c000b7867000e401219180016c7879e1913760005bb51f0c0005a0058803320106805230a0e140005a0058ee0e001c80cd2073681eba0f24ee0f933c7a7c780016d54000b401259100016c943a50fbf34f18007a0058cd03000f401b9008f7e0000a4050d869e1e1cd07a658f0002de69c0039004863c18007a01148055b0921038007b4f32069e3000f400b1a50f7734818007a00588026b360e6c0005a0058d94dd80016e40c080016801434c0e980005a0058c787000f4030501b9407dd02d46d0000a6dc3dc1f1af4b1e0005bbb000520086d8ce001cc98e08fde3d6c00168015b340c003d006c402258a9c0039013a7183000e405e9019a6c4b01c0039f72d279d8797b760005b4a0c003d0049401a99c9c003900aa7c87879653760005bbf3800738f3800737b3760005b530002d9a0e001e8033201c0807ea023aef07bc000520054c34cb9ea21e5cbf00016801420092d9ce001c8044b081e4a5ecdd80016d50000b71a2a3af760005b4a1c003d005a402c500ce403bdf40fd0000a400a9c61c0039020341119048242a959e3809d9e4a1d287a5da78c003d002c66818007a00dc8047be4380072019ef187081ea27654482fca000a400e5aa1c1ac018007a00588024b7138007201a2f906001c808920264d80e001c8127b421e30f373e3dbd432f58002900274010db080029007b61e6547c31ef4e001c801731e0c003d006f40231e738006a02b0d806001c80cc20370ee1c003504547893a649c27840f392c64b8b6036003ceece001c802db713800720130f906001c806ca01f0ee0f0d26e58c85c0016eec001480223633800720102c54e001c805f38c18007201fc81123603f090b2c6dfba47b400148013b910005200be803db0b3800720170dc9c003500f36683000e404cd0385751e31dd3800620054ee0c0035006641061) (by decide +kernel),
   .block (n:=15) (q:=0x83) (by decide +kernel)⟩
private theorem forbid0_49 : ¬ Occurs false (bitsOf 2696484) :=
  fun h => h.chain 3 2 6 4 2 2 8 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_49_6 s0_49_4

private theorem s0_50_9 : Secured false (bitsOf 2958756) (turn false (bitsOf 2958756) 9) :=
  ⟨.block (n:=15) (q:=0x2c0fb47663e11cf476b1f1c709ba60005a0050cfc000b4019500857c8000a4030500e06146001a808f3f8c002d9a1e15c284acac6b9047e000b776000a40111006066e000a4026100b46cc001280752020ac606001c80a2a0560ca0c0035) (by decide +kernel),
   .block (n:=15) (q:=0x2c0fb47663e11cf476b1f1c709ba60005a0050cfc000b4019500857c8000a4030500e06146001a808f3f8c002d9a1e15c284acac6b9047e000b776000a40111006066e000a4026100b46cc001280752020ac606001c80a2a0560ca0c0035) (by decide +kernel)⟩
private theorem forbid0_50 : ¬ Occurs false (bitsOf 2958756) :=
  fun h => h.chain 3 7 9 9 2 2 8 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_50_9 s0_50_9

private theorem s1_0_15 : Secured true (bitsOf 3111440) (turn true (bitsOf 3111440) 15) :=
  ⟨.block (n:=15) (q:=0x10473a3cb1ef07271e0c7b11d50d61980002d00284011500656aa3000e4029500c5403950104778c003101417700012e00c0035b03f00e58e9c7167000d7c8c0031004a401a1008740299) (by decide +kernel),
   .block (n:=15) (q:=0x43) (by decide +kernel)⟩
private theorem s1_0_7 : Secured true (bitsOf 3111440) (turn true (bitsOf 3111440) 7) :=
  ⟨.block (n:=15) (q:=0x43) (by decide +kernel),
   .block (n:=15) (q:=0x10473a3cb1ef07271e0c7b11d50d61980002d00284011500656aa3000e4029500c5403950104778c003101417700012e00c0035b03f00e58e9c7167000d7c8c0031004a401a1008740299) (by decide +kernel)⟩
private theorem forbid1_0 : ¬ Occurs true (bitsOf 3111440) :=
  fun h => h.chain 0 1 15 7 5 3 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_0_15 s1_0_7

private theorem forbid1_1 : ¬ Occurs true (bitsOf 2394256) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=37606538) (by rw [e];decide +kernel)

private theorem forbid1_2 : ¬ Occurs true (bitsOf 2393232) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=37520386) (by rw [e];decide +kernel)

private theorem s1_3_20 : Secured true (bitsOf 3816848) (turn true (bitsOf 3816848) 20) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x203) (by decide +kernel)⟩
private theorem s1_3_18 : Secured true (bitsOf 3816848) (turn true (bitsOf 3816848) 18) :=
  ⟨.block (n:=15) (q:=0x203) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_3 : ¬ Occurs true (bitsOf 3816848) :=
  fun h => h.chain 0 1 20 18 5 3 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_3_20 s1_3_18

private theorem s1_4_3 : Secured true (bitsOf 3099856) (turn true (bitsOf 3099856) 3) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_4 : ¬ Occurs true (bitsOf 3099856) :=
  fun h => h.chain 8 3 3 3 3 4 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_4_3 s1_4_3

private theorem s1_5_30 : Secured true (bitsOf 3048912) (turn true (bitsOf 3048912) 30) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_5 : ¬ Occurs true (bitsOf 3048912) :=
  fun h => h.chain 2 9 30 30 3 4 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_5_30 s1_5_30

private theorem s1_6_19 : Secured true (bitsOf 3098064) (turn true (bitsOf 3098064) 19) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_6 : ¬ Occurs true (bitsOf 3098064) :=
  fun h => h.chain 2 9 19 19 3 4 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_6_19 s1_6_19

private theorem s1_7_20 : Secured true (bitsOf 3875792) (turn true (bitsOf 3875792) 20) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s1_7_14 : Secured true (bitsOf 3875792) (turn true (bitsOf 3875792) 14) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_7 : ¬ Occurs true (bitsOf 3875792) :=
  fun h => h.chain 0 11 20 14 4 3 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_7_20 s1_7_14

private theorem s1_8_4 : Secured true (bitsOf 3913864) (turn true (bitsOf 3913864) 4) :=
  ⟨.block (n:=15) (q:=0x1c3) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem s1_8_20 : Secured true (bitsOf 3913864) (turn true (bitsOf 3913864) 20) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x1c3) (by decide +kernel)⟩
private theorem forbid1_8 : ¬ Occurs true (bitsOf 3913864) :=
  fun h => h.chain 2 14 4 20 4 4 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_8_4 s1_8_20

private theorem s1_9_3 : Secured true (bitsOf 2376840) (turn true (bitsOf 2376840) 3) :=
  ⟨.block (n:=15) (q:=0x370f6e7e73f90f3926838007b3b0f2a5e0000b77e7000e40121006961418007a019080742020ec39c00359c4c00398c4c0039018578198e3c796758e8e3919bb1d8884c0016801438d18007200d08042be40005201828070201f8cd00014809ba02a880b7b349fc9433c787e01c90002dd6da80002d00286700005a00fe805020180f19c0035cf4c0039c61e3c9df49ce6001ed4d3000f72e7000e401b5840e001ec3c3a50f500002da61c0a4718007a00588024bb43920005bb900053340002d0061403e9011b780000a407e1021840d15841c00398b0e1c790718e7e39399b1fdc77f0002da5000168024200d08042be40005201828070201f8d9180062027280acb6000094142d) (by decide +kernel),
   .block (n:=15) (q:=0xd3) (by decide +kernel)⟩
private theorem forbid1_9 : ¬ Occurs true (bitsOf 2376840) :=
  fun h => h.chain 4 1 3 3 4 4 4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_9_3 s1_9_3

private theorem forbid1_10 : ¬ Occurs true (bitsOf 3731080) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=21266347) (by rw [e];decide +kernel)

private theorem s1_11_20 : Secured true (bitsOf 3729768) (turn true (bitsOf 3729768) 20) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_11 : ¬ Occurs true (bitsOf 3729768) :=
  fun h => h.chain 1 9 20 20 8 2 2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_11_20 s1_11_20

private theorem s1_12_12 : Secured true (bitsOf 3823976) (turn true (bitsOf 3823976) 12) :=
  ⟨.block (n:=15) (q:=0x87) (by decide +kernel),
   .block (n:=15) (q:=0x87) (by decide +kernel)⟩
private theorem forbid1_12 : ¬ Occurs true (bitsOf 3823976) :=
  fun h => h.chain 0 8 12 12 2 5 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_12_12 s1_12_12

private theorem forbid1_13 : ¬ Occurs true (bitsOf 3717352) := by
  rintro ⟨V,G,n,g,f,a,S,ga,e⟩
  exact S.deny ga ga (z:=15156596) (by rw [e];decide +kernel)

theorem all : Restricted := by
  intro k n h g
  cases k
  · simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (forbid0_0 g).elim
    · exact (forbid0_1 g).elim
    · exact (forbid0_2 g).elim
    · exact (forbid0_3 g).elim
    · exact (forbid0_4 g).elim
    · exact (forbid0_5 g).elim
    · exact (forbid0_6 g).elim
    · exact (forbid0_7 g).elim
    · exact (forbid0_8 g).elim
    · exact (forbid0_9 g).elim
    · exact (forbid0_10 g).elim
    · exact (forbid0_11 g).elim
    · exact (forbid0_12 g).elim
    · exact (forbid0_13 g).elim
    · exact (forbid0_14 g).elim
    · exact (forbid0_15 g).elim
    · exact (forbid0_16 g).elim
    · exact (forbid0_17 g).elim
    · exact (forbid0_18 g).elim
    · exact (forbid0_19 g).elim
    · exact ⟨rfl,2786640,by decide,0,false,false,by funext i;simp [alter,rot]⟩
    · exact (forbid0_21 g).elim
    · exact (forbid0_22 g).elim
    · exact (forbid0_23 g).elim
    · exact (forbid0_24 g).elim
    · exact (forbid0_25 g).elim
    · exact (forbid0_26 g).elim
    · exact (forbid0_27 g).elim
    · exact (forbid0_28 g).elim
    · exact (forbid0_29 g).elim
    · exact ⟨rfl,3245616,by decide,0,false,false,by funext i;simp [alter,rot]⟩
    · exact (forbid0_31 g).elim
    · exact (forbid0_32 g).elim
    · exact (forbid0_33 g).elim
    · exact ⟨rfl,3901296,by decide,0,false,false,by funext i;simp [alter,rot]⟩
    · exact (forbid0_35 g).elim
    · exact (forbid0_36 g).elim
    · exact (forbid0_37 g).elim
    · exact (forbid0_38 g).elim
    · exact (forbid0_39 g).elim
    · exact (forbid0_40 g).elim
    · exact (forbid0_41 g).elim
    · exact (forbid0_42 g).elim
    · exact (forbid0_43 g).elim
    · exact (forbid0_44 g).elim
    · exact (forbid0_45 g).elim
    · exact (forbid0_46 g).elim
    · exact (forbid0_47 g).elim
    · exact (forbid0_48 g).elim
    · exact (forbid0_49 g).elim
    · exact (forbid0_50 g).elim
    · exact ⟨rfl,2794836,by decide,0,false,false,by funext i;simp [alter,rot]⟩
  · simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (forbid1_0 g).elim
    · exact (forbid1_1 g).elim
    · exact (forbid1_2 g).elim
    · exact (forbid1_3 g).elim
    · exact (forbid1_4 g).elim
    · exact (forbid1_5 g).elim
    · exact (forbid1_6 g).elim
    · exact (forbid1_7 g).elim
    · exact (forbid1_8 g).elim
    · exact (forbid1_9 g).elim
    · exact (forbid1_10 g).elim
    · exact (forbid1_11 g).elim
    · exact (forbid1_12 g).elim
    · exact (forbid1_13 g).elim

end TwentyTwo.Double.Cert
