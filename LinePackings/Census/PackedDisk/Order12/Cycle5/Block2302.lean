module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2302

private def images : List Nat := [
  0x10123090aa3e0d100ca82244652ef510143090cb464f0204a30092a3d911009052246756ed0100a3090ca464f100c874244552ed20182b38ca44a15010cc4094eb4e91201ca8184cb5112952026d9060114f0104c419caa46d30004a3008893d910104e42986856d3128082328693ef1008866290e856572014e408ccb4e1510146611c8856d3008865220c74ed50104c42a8674ef11200a34a84646ef2014c408d4b45d30104a3328893ef1452427d9460119101186b284e8491495a026d1060114f3008e5090cb4e1500948200d493e0d0008c408caa45d33004e51188856d3011c2b314644a91100c86114e8565710088619ca856d3049066d602011cb011c66285095116951066de02011cb01844441ca64ed52018a30916a464f01a044094e656d33080e51188856d31180e5110cb4e150100c408caa45d3008c4b398854a910104c9214675a91001066ca02011cb002026c9060114f0104a7198895e9100002611464424f000065c1c201189000008b0861214f000027a14601191b80829290c33a15a00829290c33a173004e9220a232d5000829290c33a15008c4a314e4425720142a30d2441d60089433232bbd2b010505224eb55a7008d4232369ad2f10092429f4bc4ed000921221479daba5a607184c229101009633a888366b75ea08184c229124081784aaa79da5b56607184c2291020054332ca93e29308148224ab3da5308127220aa5da5118167326aa45250009011a4eaa56d008d222290badaf61014b2a2893ce30008e11a0c9a6ab008d02224eaaeed30816442aa93da5118176522a93d25100d422a568a5ed9a477aadc56c0c0b3aa08184c2291251017a49e8834e3bbaa08184c22912024759adc56c0c001015549e8834e330816742a8935659d2e07184c229101181683aac9a565118177526c8a565abac08184c229121101754aac8a5e7008d222a88836ef75aa08184c22912b52607184c22910ada607184c2291003aa08184c22912052607184c229101181643a6ca45653081663a68855651101442a4cb45e70105633a70ab56900012229e8834e301056442ae9ada7002607184c2291022816a322674d23011521221479db70101463a6682d23008d62326eaad3100914229f2bb4f151016a322674d23055c08184c22912acec07184c22910bd5c08184c22912201521221479db7bce807184c2291061016a3a6682d230114e11a0c9a6b7008d622a8c9a62f000941224a89ded04e807184c22910b55c08184c22912756c08184c22912b4e807184c22910010145322674d2300894332ca93e29001c08184c22912002407184c22910000007184c22910,
  0x950d600910595af000cc1008e9a551000735a5c78b080000e98cd835b880001c09b086121510000e2326682d23a4ac6408107308a001862004e82d12819c820052a35569d8714d5877a88050988200d493e1740950200d2bb5d52024c408cab45d54d4735ddc78b0809dc714d5877a880010cc12aceaa671019c8200509355400948200d2835d50090e200d0aad93024735d5c78b08004ce98d1835b88000950200c8935d5acce98d9835b88040a0a30092a3d968190e10092bad952018a3091493e1701a044094e64e970190e10090aad9304c714d5877a880009c83009093554201923090aa3e1704a026d1060114f00a0a30088a3d932014e11a0c9a6b79d4714dd877a880a4ae6408107308a008883424aa3eeda22427d9460119191a0820054b354f0104e532c6856691010651190756d350988200d6a464f50ac8200d493e0d2018e408d4b4e0b0104c33acaa4669a49066de02011cb201865090e85657959027d14601191500547118895e270004a711889562730050611c895eab100d05110eb564d0100a839824526701a0820052a354f00910200d2ab5cb1008871a0a95ead00046611c88566b10090619c895eab0100a7328244a27300905090eb564d0008e408cca4e0b100ca7118895e91100c86115095e8f00904819ca652d35090c30094b45d350a8c30092b45c945e427d1460119103882b40ca4524d500943090cb464f71010532a695d2395e026d1060114f01844941ca65aa940a4a30094b3d917009611a0c9a6ab2015230914bbe0d0094c30092a45c90090a30092a3d91000923090aa3e0d2300e55a66855232300a75a8244a270100e53266855232018e11a169a6ab0104c819caa5e69001027c9460119120186b284e84914000ce100909ad890104642990756d300048300909354f5101230914bbe0db3a8664a00121650184c41156a464f0100a3091493e0d3004e44a04656eb15948200d493e0d12152200d4bbe0d0288c408d4b45d37008665a0244aab1180822a90936ef018544114cb464f0184c4114eb4e913004e442c464eab1100a3224ca46ef100ca8490465a8f922866de02011cb942e26d1060114f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0xe0b8d071b18071b1a0d1328061b280c1ada061b240b8d3f05132f05132e0a0a8d0900b90800d7071b1905132c05132b061b29061b25051330061b2705132d0400f9038770020011010004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x1716b7061d8f071d8205169c061d8d071d80071d840516980516951716ec061d68071d5e051676071d7f071d830d1691071d5c16182e1208d20f1e61120ae9061d8e0c0ebc051697061d94061d9005169e11016c1500a6061d671209c8141987051672139972120b0a11016a0400780f1db50f1db610170a0f1e62071d8105169a051699061d95061d9105169f061d9305169d071d5d071d5b071d5f0516740516730516700f1e57061d69051677)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1b133c1993371b076c18000c1a8005198767180005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x261d85261d8b291694261d89291692261d61261d6529166f261d86261d8a291693261d622d1db82d1db7211709308f832e89c52d1e6322169b231d96231d922216a02116c62116c520016d1f011a2f1d602216752e8ae82e88d02e8b082d1e582c80af2b8077261b1f261b1b261b22261b202a09b329132929132a28998327923c261b1c261b21251245249252231b2a231b2622133121135a2113592001441f00d81e92071d05f31c1361)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xb8d550b8cf40b8d5a231d88231d87231d8c4116963f1da03f1da23d16c83f1da13d16c73f1db93f1dba3d170b2e96b62e96eb231d64231d63231d66411671231b1e231b1d231b234012463f1b3b3f1b3c3d135c3e196b3d135b3c93403b1a7d261d7d261d7a261d79261d7b3a12b0261d59261d583989e6261d7e261d7c261d5a2d1db4160bc22d1e60369b2c3880bc378bc02d1e56369b2b200169261b12261b16261b14261b13261b17261b1535809a3486641c07973312063285f22b80f831062b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x71d76071d74071d78469247071d73071d774592b21618330f1e5e11016b4412434318dc1101680f1db20f1db30f1e5f071d75071d56071d55071d570f1e55071b0f071b11420093071b10020010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x470ac3471685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x4b87974c876d4c87674c876c4b87944b87704abc0049805e4885cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4ef8894d788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4ff88a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x5812725785fc568105558d9c541b2e5196a9540c4f538039520024518ad850802b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x72402b71f20b70e4ac6fbd316a96f36a970c6fb0e66c198e6e64016d98e06c199a6b402c6a8b206a8b1069996e699974686fd267ce1266369965c5db6404116380816245f461e44260924e5f12375e84ff5ddcfe5a0c595cecf25a1b395bd3e05a1b3e5953e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x784cc77746fe764e36753a3074c6be73802f738026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x9008c9900ae3900b048f20fe8e05d08d005f8cc03d8b555a81eeda8a5ab28989cc80304784bbfe88643987d3dc8509e88605fa850df684bbff83505b825ad28030467d31eb7d31107d30e47d4e9581ecaa7d4e6b80369f8030488030497c80b27f007f790f827d4d337e53907d4d087c829c7b8c517a03c4790e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6a96866a8ac4920d4f918000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x784cbc774a1b764e2f753a3296cb1295003a520028784cc294ce3a764e33753a317763bb930034520027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0xa08f87a8dac5a8d9a95ddcfda08f5c5a0c5aa7d3339e0919a23050a2304f9e09c0a23051a66ecca43db3a55c8da43d5fa236a2a236a49fcd2fa35d645ced01a236a3a0adaaa1dad3686cc35a1b3aa0ad6e5a1b3f9fcd2e59550e5953e49a4dc099ccc89e14899d84c89c823e9b01039a4dc699cced9803cc97cdc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xbdad1599ccbe6a94326a9492c0190fc3704cc2f3cebbeffd6fbdb56a96b86a96c96fb1edc164f06e6404c01970bae46e9a4d80bf6144be555dbd8ee56a891e6a8af86a88d86a8aea9a4d90bce4e5bbef909a4d95bad0aab9689c663043663044b8e521a55c8a66369eb7849bb66418a36677aacb0e67cde866369d66369bb589b9ade3b0ade8c866369cb48465b384e2b2023aac8298abe91d61e440aaa7cdb14ab3b12743ae83c2b0048caf0b24ae83c4686fd367ce0e66369aadd3b5640412ac80acabe40861e445aa9993a9bbef5e850d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xc538e8c41a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0xe0e9bde0e92de0e92cdd27486a934c6a935ddd2d47c164446e6407c01992bae448dc94c3de54eadf36afde54bd6a8793dd0f26dc89556a8783db6fd5da36a7d94e0dd94e39686fd567ce0d6636a7add39ad8848fd7036cc9030ad60064abe40761e444aa9992b13bedd5052bd4850ec90311cc0310d30260cc0311a8d4ead18f26a8d4bdcf0783cf0793a236afca0955d2ed07d1a748d0692dd069bdd1ad47cf134cd0692ccf135dce539acd048fcc030a9c836ccb8064ca14c3c90310c88260c7ce34c63a37)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0xe8ba2e94ce39764e34753a37776448e7000ee7001ae48011e6003de5803be5803ce48010e30011e23a2ee1800ee1801a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2302
