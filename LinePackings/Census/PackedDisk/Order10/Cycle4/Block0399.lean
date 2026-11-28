module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0399

private def images : List Nat := [
  0x31002531f14cc44019ca4c5928090f980ab330c01220e9288c11804742695b5b350811711270008c8892b33a515080f6112732040241ea9344c300927a62b1100672a69644c81008e92a0d6288014a0879e40232224acce8090e980ab3300233a645b5106c102049c451e2a20053721a702880141c869cc40090c7c951138c02412c9add161813511235008c9092e34044019887c950110066223253c02332445b910310024327053c44019ca84989741020498451c460114e84989130c024a0a7a40481853521ed12080331cb9c4ce408106115233080129c884cce4081261151011023418e9ad2374e2c3a88012080329cc94404718535220d121c604d4464448200cc83a6b011023394c94448610137197193c04508ed440047a05361a0b93c48800ea2320e009046c94771880129a88490269813511d1009c644d506954440810619d371902041845490271813511919b20e32080129c08184b2224d981661348883e62598114118f6896604d0474642618114114f7096604d04645862004a722137098604d04544043090e5426d989860450453e607184b2220d589c604d0464402598114118f009860450453c50200ce6ad33138803326b4c450200cc5b933038468226b2b44e019845cd3134002411af548ce009046c152901ea244cc48c53019845c52f34802411af545408b093339236c44a980e923991011423bd126c448900ea238d0009046c94f14804619e95c6009288f33123001ea244cc48c008288f331237824a244cc48c0f011423b51069e137a869200cc1008a8a5f369e4f8a86920050019c45a59233040221ea84c4a3008c7a6331280461a2974e6f122003a88c5444c980e92384c3008e8a66b71880129a8945a6408127115189880129c8935a281813511c97026c2244a89de269813512096188012a0893ccc1008a9a62f128c023a4c8a60269813511c993c4a880e92300261151449e701880129c88344e019844c552144066112f548483008c7aa51128c023a2c9a60271813511894444a900ec23a0f122403a88c03c48800ea23048011467c991120c02320a93ccc100888aa4f1400671173625065081271191819020498453c06408106114f,
  0x119b08f428e33354204dc44c6020114879db3045c614d486964022a023b50e0410234d8e59452610117196913d8404e065a66022a023b50e8a880149c869c0243a003a88c9b9020418451cc40090a9b5f131002429b27c44e300919312b020468366b2bc44019cc9ad31100cc911714bd0f508128118768910900ea238ca100928a5ed8808a908ed43a00121e469d5268952880e9238c810090929ed310025324f8a4c8100928a9ed30804629317ca081008f928ed30048811af5490253e403b090308045222f6cc020114879db10284023e293b4081008f8a8ed0100242a2d3bc440198a4c5f230048711b0548460118e4cd7011804531f14cc460114c9bd31018486c1e55ccc012a446bd311008c899e95cdb2508117112700048791a754402536203a48e03542045c449c440198a4ce2f30048811b253d8022a423bd108494203d8449c460118e8cd2b0008a808ed438460118e9452b11006731698c8440198a8a5f311006731699c4440198a9a62f30048911af5444033a245a5929890e800ea231c2442403a88c80952780e9230c2011488be4d110067320b9a4460114c7c669118045324f8a4440198a4be50110066293193c40332444bd5011804531f28a4460114c849e914d660450463c52618114114f020467419359620232624acce320402418a93cc40090c7c553038c244da55c58e200d3441637308014d0a89cc40090c93d516008e9892b3404e30093532299b0801450a79cc20114e9410d310024321253e0c938cb10089038c244d5069622449a02acce5008e989303360e3009353123308045424f43446011909a5cb8cd840244672e0810092629e790910680ab33802342645b50f8c9840244672e0a10093625e70008e8892b33592510113090f5008c9892e342325100f3090d008cc9916e4400233a645c10d61002449d051e0a9204c3008e9414403cc2434040090c741473288014a086bcca200527220d13080349cb8a44a200d27322914d84045c65a44c200d19ad2f1100662a714bde0232624acd078910980ab330c40094c9bd313080453a6d440c2011888bd521180463a295ccc012a6e8a48c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x242ddc47643456381111b1518c312443d50843ef904632208bfe2b41a8568320fcffe1a291e34524c68a4684e96f1ccd4a318440093bf0d139b1a280a1124502248a8449030892083d23a446ba888d75211ae9a235d38777130e66d616cb3e049c346e9168d12481a249a2b2f34568348d14951993b80824501069b0c6112024f0a2b2f28568318ad49311dd602f72245b2cd81270b142ea2285e505b2ce812710158ce62b1c10563c10640f9058042176ba42e7908960a2025222021be850b9689ce4d12c14004a44c0438508d74b10b57a00c5883f8a800316b0e03cc1a0384320e305dd6a0ba2be156ffc274c0008bbd0892240fc6941a0f0808c0701157a0b02b01056b018ea7031fbc04a7b4046030031c3),
      (96, 0x23b2c44765b08ecb589609737b2a26c63dc2ada09b065c3591f2662ef0cc5dd998bbd33177c542624a84c3950988331780542628d2433198bbf320bf22b419468a060ad05e0115822b525456a468089dc09ce7a31844468a0a9711c32da7065f6230bec45982ab016cb40344948c66eb0c611315a0c02b523c5ee450b659c142fea2d9678563bf982ab112c146021b5850be08960a1010dc25f6224bec440bdc9a12c13e139cb82ae00008a262e23825b4e04b2418055c050115904e2eaca84c1938bb4271766571f649c5cf138ba32a132454264ca58f21431be0d00564e2e749c5d113315720b1b4049d38689ca84491608920a235d4c46ba7905903024e0a344908565e590886223b2122b2f2096c6891d90e),
      (8, 0x3a252272204ce087c8c618e18c3145b4e08bec450b65c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x11aea0235d3077712a75f9f4fa4349f48f50a4c30209134ab24c85261447757a75f9b142ea09d7e790a3102146ab0bb5ce9d82012c3560a172c4ec0fa851ac846ba508d749145d5a9a693d3377789d9cd0bbad09568512c4c38449110892028526801056a255a1642933a92ba8c4ed601ec4303d88528b1761162ee9ec443480ad69015b10e1faa1c3e84387e4870f8d06126a0c24b4184ca7b10b0f6212a2c5d6458bb67b10f1202b4a4056a4387f0870fad06128a0c2753d8a2c8e1784f828d1f05134687828d0ee0fe0471fc0bd3d8a248b1780f629c9ec5193e0a248902510a359a1c3c642933c83036c1602b2002073d8a8e7c1474fe0731f051c3d8a9c7b1510f629a1ec53a3e0a767b146cf38921df0ed),
      (9, 0x8d68f11dd48111a1c274b72559234fa68411244c224810f48e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 4, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 4, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x300fb8601f7e111a218059d300b45088d0abe0efd78396aec5f4581492b0294160528ae07495b89e4b4241c22473ac809d581516af3b3158285aac07855814ca81ef9503e0a98668529660a52cbd46341a94b575296aca52d4546472a847d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 4, 1, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 3, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 4, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 4, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 4, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 5, 4, 1, 0, 3, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x6c95c2d73a95aac67b4d07d6310d4cd0299a0046338223668144c62241964cfb21a3163111ec622458a09db0c0a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x1dc428bb8832740fd0ed17cda6e2534d076753664e221a1ce7fc39cff3739fe4e73fd5ce7fe39cffa739722e82235a6e1c39cb9373972ee72e55c4434b888677110cce51f71c443830c01b708248de1e55ba31fb6f14b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x4407f4699b070a23ee1a4254288ff8511fad934ea1c30134cd828511f0d335ea1c31cb4cd818511eec621ae1447e4288fa8511f30d212e144804288fe8690930d2121963f14288f2631124ff5d6da672cc256f77d11d0d36751a672bc1863f69b3a104a3da0640938411680ad9cf4ba9de78bdbfd7237e1c94d367599a03c3400106680eed36755a672c34d9d17d11d2f46069a672b3e47957a3032f4606dee947b841157a2d9af45b39e78bd3558fb699cb4f05bd99c080b34076)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 5, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x236323b947b38c8bef160ece28061c487b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 4, 1, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x12b3696566cd4acd9e870c6f2b368a566c7ca4ba5a1aa59444e32525d3cacd96959b25444e36566c6ca4a0b95b98b2b42b1d4d97ba8f7b95b9872b42a27c7face9cba9d39773d440282d9250d57ea0b665416cbe82d98d05b30918fd1382bba7c5c9cc9c3891911b2b72de74e59ce9cb79d39693a72e2706454e0c249eb9f13a747670611cad0a095a135364bc1c20954058199933a0f3c6266a162cc99d1982def2fc9365a9df4ad0af949649292c999c10f49c0ae9282b31f25123e4a3c8c88e9025451f250a3e4a2c7c9438f928d1f25058a094477187)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x574ca795a15d552bbab4398cadcc695a15aea6cc5d47be4adcc495a1533e3ff256e5dd62ba39ea2053e2e5eaa6124adcb895b96957a9027ae7d5550a295a1432b426dca40154d288a889aee104ae02c0dd3e8f679e314d92975ae3a54adcc895a1612b731da004533822193815f4c2636964eed25696a4ad2b495a518a09c51850c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x959b4f55354a1a42c54d274a9a4e2d9348a1c300cacda6959b372b367e1c31c4acda3959b212b3672aa6cccacd97959b270d216aa6939d4d2708690af4b2032566c74acd8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 4, 1, 0, 3, 1] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x22c3f04acd988690b35349caa6937c34856a5906d55322abc69fb94801a9a50f5138f296566d8ce84a9a4f9612042c2407d78ae7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 4, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1611f2e323164646b78c9349670ef6ca04c5847ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 4, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x770fe6ed17d314278e20077be91297d21bf0c2cae101b4c1952b7d224dce80039cffec01d38e72e66fa4375f486dbe90d97f217efa4303b8860bdade2e72dedce5bede0aa57410bf766901ce5bbb9cb79618038c3008d8601136f14c6de2a4dbc546ea1b85cc2a861813ec3027ae00685b81dfb601476b077d86051da40d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (76, 0xca1707943faf7e497650b82e157550340937e740695705c01c41c023bf8047768c7fbdf91b7942deb285bc6f68d481b7f5943f9f287f36e89f7c763779dcb73718cbe3b16ccee549b6cadb698d1ecf197d805516c027ad80116bc85fca16f3942ddf5ad206ac1b4c762a3a901df285c2e50fecc19279942e1340c02e9943ac19d15a55c0f00710e81814d03027a31ff306472650b7eca16f9a0602f40c05650fe9ca1fd18333eb1d8de66b2a3cfe3478ec5b73b952e6b2a4cee5479acb73301b85b009fb60047972183285bee50b7bc92de39116571d8a96344f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x2203fc4407fc880ff7942e6f886967389b1e9a5c9c433ebc24fbf74e1eee9c43dd388388745720e80ef954bdd3a73285cd650fffe5b015d86febb6a1d761024ca1733943ffb06487650b9873a002e73ffdce7feb9cfe8739fd38334b1ce7f339cfe7739fd8e73fad8c43731886c6310dac621bfac2fa39cb9ae2121d944005ce5cc7389b2e9a5cbc4239396c05b9cb7c7396fce72e6f9046df528d47396f0e72deba6971f41703e82e0bce26c39c4d7f2d814e5b027cd23bf9a47739cb85739707c424f396c02b9cb84e4125dc7aea9ce5c1318894e2152b9440018c449e5c7f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x1bc971e00e1ef39361e726bf463fc3792e5f39364de4b93ce4d8f9715c6de2dadbc5b1b78de36f1bbb60038c62183c442fe3b14c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x8d8c9f1b1996363307e48aae71359f922a7ecb71fd0876e691bfce1b3236377c6c6ea8d93d11b278f9c320fc8940f91293cd2383e03617c894af91297f2258be44b37c0636bf8d051b1d46363a67c8e9bf91d3df0187fde2767bc4edf789ddef1407de281fbc5008c8bff191816323014583b28b0769160ed628048c500938a019314026e280697b07b2f40d81ea2137d44267a0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 4, 1, 0, 3, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0399
