module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0680

private def images : List Nat := [
  0x1012309147c1ab100ca8224ca5de551014309168c9ed0204a300947b233100905224eadda70100a309148c9ed100c87424aa5da520182b38c8942ab010cc409569d22f201ca81856a224d952026d900229e70104c419d48da6b0004a300927b2290104e42990ada6712808232927de270088662910acaef2014e408d69c2ad10146611d0ada69008865220e9daad0104c42a8e9de271200a34a8c8dde52014c408d68ba750104a332927de29452427d9402322701186b28509228f95a026d100229e73008e509169c2ad00948200d27c1b50008c408d48ba6b3004e51190ada69011c2b314895227100c861150acaef10088619d0ada6b049066d60023963011c662852a22d1951066de002396301844441cc9daab2018a309148c9f701a044094cada6f3080e51190ada691180e511169c2ad0100c408d48ba6b008c4b398a952290104c9214eb5227001066ca0023963002026c900229e70104a71992bd2290000261148849e7000076be234a880000008b082429e7000027a14023227b808292906742ada008292906742ed3004e9220465aab0008292906742ad008c4a314884aef20142a30c883ad300894332377a5730105052256ab4ef008d4232335a5f710092429f789db5000921220f3b575a5a60718445220d1009633a906cd6975ea0818445224d4081784aaf3b4abb5660718445220d20054332d27c52b30814822567b4ab3081272214bb4ab11816732748a4ab0009011a554adaf008d2222975b5f161014b2a3279c690008e11a134d56d008d0222555ddaf30816442b27b4ab11817652327a4ab100d422a514bdb79a477aadcd81804b3aa0818445224d51017a49f069c69bbaa0818445224d024759adcd8180401015549f069c6930816742b26aca99d2e0718445220d1181683ab34acad11817752714acadabac0818445224d1101754ab14bced008d222a906dde975aa0818445224db5260718445220dada60718445220d03aa0818445224d05260718445220d1181643a748acad3081663a70aaca91101442a568bced0105633a756ad3100012229f069c6901056442b35b4ef00260718445220d22816a322e9a467011521220f3b6f50101463a705a467008d6232755a62f00914229f769e3351016a322e9a467055c0818445224dacec0718445220dbd5c0818445224d201521220f3b6f5bce80718445220d61016a3a705a4670114e11a134d6ed008d622a934c5ed00094122513bdab04e80718445220db55c0818445224d756c0818445224db4e80718445220d010145322e9a46700894332d27c52b001c0818445224d00240718445220d00000718445220d,
  0xa4ae64080e6115100888342547ddaba22427d9402322791a08200566a9f50104e532d0acd27101065118eada7150988200d48c9f750ac8200d27c1b52018e408d69c1750104c33ad48cd2ba49066de00239632018650910acaef959027d140232275005471192bc4e90004a71192ac4e930050611d2bd569100d051116ac9af0100a83988a4ce301a08200546a9f300910200d56b9731008871a12bd5ab00046611d0acd6910090619d2bd5690100a73288944e33009050916ac9af0008e408d49c16d100ca71192bd229100c861152bd1f100904819cca5a6b5090c300968ba7550a8c300968b93345e427d1402322703882b40c8a49ab50094309168c9ed71010532b2ba46795e026d100229e701844941ccb552b40a4a300967b2357009611a134d56d20152309177c1b50094c300948b9330090a300947b23300092309147c1ab2300e55a70aa4672300a75a88944e30100e53270aa4672018e11a134d5770104c819d4bcd2b001027c9402322720186b28509228f000ce100935b131010464298eada7100048300926a9f151012309177c1b5bbea76ce234a8800184c411548c9f70100a309127c1b53004e44a0cadd6515948200d27c1b512152200d77c1b50288c408d68ba757008665a08955631180822a926ddf101854411568c9ed0184c411569d22f3004e442cc9d5651100a322548dded100ca8490cb51e5922866de0023963942e26d100229e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0xe0b8d071b18071b1a0d1328061b280c1ada061b240b8d3f05132f05132e0a0a8d0900b90800d7071b1905132c05132b061b29061b25051330061b2705132d0400f9038770020011010004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x1716b7061d8f071d8205169c061d8d071d80071d840516980516951716ec061d68071d5e051676071d7f071d830d1691071d5c16182e1208d20f1e61120ae9061d8e0c0ebc051697061d94061d9005169e11016c1500a6061d671209c8141987051672139972120b0a11016a0400780f1db50f1db610170a0f1e62071d8105169a051699061d95061d9105169f061d9305169d071d5d071d5b071d5f0516740516730516700f1e57061d69051677)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1b133c1993371b076c18000c1a8005198767180005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x261d85261d8b291694261d89291692261d61261d6529166f261d86261d8a291693261d622d1db82d1db7211709308f832e89c52d1e6322169b231d96231d922216a02116c62116c520016d1f011a2f1d602216752e8ae82e88d02e8b082d1e582c80af2b8077261b1f261b1b261b22261b202a09b329132929132a28998327923c261b1c261b21251245249252231b2a231b2622133121135a2113592001441f00d81e92071d05f31c1361)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xb8d550b8cf40b8d5a231d88231d87231d8c4116963f1da03f1da23d16c83f1da13d16c73f1db93f1dba3d170b2e96b62e96eb231d64231d63231d66411671231b1e231b1d231b234012463f1b3b3f1b3c3d135c3e196b3d135b3c93403b1a7d261d7d261d7a261d79261d7b3a12b0261d59261d583989e6261d7e261d7c261d5a2d1db4160bc22d1e60369b2c3880bc378bc02d1e56369b2b200169261b12261b16261b14261b13261b17261b1535809a3486641c07973312063285f22b80f831062b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x71d76071d74071d78469247071d73071d774592b21618330f1e5e11016b4412434318dc1101680f1db20f1db30f1e5f071d75071d56071d55071d570f1e55071b0f071b11420093071b10020010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x470ac3471685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x4b87974c876d4c87674c876c4b87944b87704abc0049805e4885cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4ef8894d788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4ff88a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x5812725785fc568105558d9c541b2e5196a9540c4f538039520024518ad850802b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x72402b71f20b70e4ac6fbd316a96f36a970c6fb0e66c198e6e64016d98e06c199a6b402c6a8b206a8b1069996e699974686fd267ce1266369965c5db6404116380816245f461e44260924e5f12375e84ff5ddcfe5a0c595cecf25a1b395bd3e05a1b3e5953e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x784cc77746fe764e36753a3074c6be73802f738026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x9008c9900ae3900b048fa0fe8e05d08d005f8cc03d8b555a81eeda8a5ab28989cc80304784bbfe88643987d3dc8509e88605fa850df684bbff83505b825ad28030467d31eb7d31107d30e47d4e9581ecaa7d4e6b80369f8030488030497c80b27f007f790f827d4d337e53907d4d087c829c7b8c517a03c4790e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6a96866a8ac4920d4f918000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x784cbc774a1b764e2f753a3296cb1295003a520028784cc294ce3a764e33753a317763bb930034520027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0xa08f87a8dac5a8d9a95ddcfda08f5c5a0c5aa7d3339e0919a23050a2304f9e09c0a23051a66ecca43db3a55c8da43d5fa236a2a236a49fcd2fa35d645ced01a236a3a0adaaa1dad3686cc35a1b3aa0ad6e5a1b3f9fcd2e59550e5953e49a4dc099ccc89e14899d84c89c823e9b01039a4dc699cced9803cc97cdc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xbdad1599ccbe6a94326a9492c0190fc3704cc2f3cebbeffd6fbdb56a96b86a96c96fb1edc164f06e6404c01970bae46e9a4d80bf6144be555dbd8ee56a891e6a8af86a88d86a8aea9a4d90bce4e5bbef909a4d95bad0aab9689c663043663044b8e521a55c8a66369eb7849bb66418a36677aacb0e67cde866369d66369bb589b9ade3b0ade8c866369cb48465b384e2b2023aac8298abe91d61e440aaa7cdb14ab3b12743ae83c2b0048caf0b24ae83c4686fd367ce0e66369aadd3b5640412ac80acabe40861e445aa9993a9bbef5e850d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xc538e8c41a78)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0680
