module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0151

private def images : List Nat := [
  0x10123090f83575100ca82254bbcad510143091193db70204a3008f646751009052255bb4ef0100a3091193db5100c874254bb4ab20182b38d285569010cc40953a45f7201ca81854449b79d62365d255b8c00104c419d1b4d750004a3008f645330104e42995b4cf1128082328fbc4f3008866291595df12014e408d3855b710146611d5b4d310088652213b55af0104c42a93bc4ef1200a34a91bbcad2014c408d174eb70104a3328fbc5334d66375d656c0c001186b2852451f19de23655255b8c03008e50913855b700948200cf836b30008c408d174d753004e51195b4d31011c2b3152a44e9100c86115595df110088619d5b4d7104d27652257a840011c66285445a339d52765a257a84001844441d3b556d2018a3091193ef501a0440955b4ded3080e51195b4d311180e51113855b70100c408d174d75008c4b3992a452b0104c92156a44ef0012764e257a8400022364d255b8c00104a71997a4533000026115093ce900007545e56a040000008b08853ce300003725656c0c0b80829290e855a7a00829290e85da73004e9220cb5565000829290e855a7008c4a315095de920142a30d075a69008943322f4ae76010505225569df7008d42322b4bef210092429f13b6b600092122076aeaea5a607184a441a51009633a8d9ad3175ea08184a449a54081784aa76956eb56607184a441a520054332cf8a573308148224f695773081272217695751181673271495750009011a495b5f4008d22228b6be3661014b2a2f38d330008e11a09aadb2008d02224bbb5f430816442af69573118176522f49573100d422a497b6f09a477aadd03008cb3aa08184a449a551017a49ed38d31bbaa08184a449a5024759add03008c01015549ed38d3130816742ad595339d2e07184a441a51181683aa9595b21181775269595b0abac08184a449a51101754aa979db0008d222a8dbbd3175aa08184a449a5b52607184a441a5ada607184a441a503aa08184a449a5052607184a441a51181643a71595b53081663a75595311101442a5179db70105633a6d5a63400012229ed38d3101056442ab69df2002607184a441a522816a323348cef01152122076deae0101463a6b48cf1008d62326b4c5f400914229ed3c67651016a323348cef055c08184a449a5acec07184a441a5bd5c08184a449a520152122076deaebce807184a441a561016a3a6b48cf10114e11a09addb2008d622a898bdb200094122477b57004e807184a441a5b55c08184a449a5756c08184a449a5b4e807184a441a5010145323348cef00894332cf8a573001c08184a449a5002407184a441a5000007184a441a5,
  0x104642995b4e2f000483008d53e33510123090f836b6bbea76ce29510020184c4115193ef50100a3090f836b33004e44a15bacad15948200cf836b312152200cf836b60288c408d174eb77008665a12aac691180822a8dbbe33018544115193db70184c41153a45f73004e442d3aacad1100a32251bbdb5100ca84916a3cad9a6a765a257a8409c6c3655255b8c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0xe0b8d071b18071b1a0d1328061b280c1ada061b240b8d3f05132f05132e0a0a8d0900b90800d7071b1905132c05132b061b29061b25051330061b2705132d0400f9038770020011010004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x1716b7061d8f071d8205169c061d8d071d80071d840516980516951716ec061d68071d5e051676071d7f071d830d1691071d5c16182e1208d20f1e61120ae9061d8e0c0ebc051697061d94061d9005169e11016c1500a6061d671209c8141987051672139972120b0a11016a0400780f1db50f1db610170a0f1e62071d8105169a051699061d95061d9105169f061d9305169d071d5d071d5b071d5f0516740516730516700f1e57061d69051677)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1b133c1993371b076c18000c1a8005198767180005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x261d85261d8b291694261d89291692261d61261d6529166f261d86261d8a291693261d622d1db82d1db7211709308f832e89c52d1e6322169b231d96231d922216a02116c62116c520016d1f011a2f1d602216752e8ae82e88d02e8b082d1e582c80af2b8077261b1f261b1b261b22261b202a09b329132929132a28998327923c261b1c261b21251245249252231b2a231b2622133121135a2113592001441f00d81e92071d05f31c1361)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xb8d550b8cf40b8d5a231d88231d87231d8c4116963f1da03f1da23d16c83f1da13d16c73f1db93f1dba3d170b2e96b62e96eb231d64231d63231d66411671231b1e231b1d231b234012463f1b3b3f1b3c3d135c3e196b3d135b3c93403b1a7d261d7d261d7a261d79261d7b3a12b0261d59261d583989e6261d7e261d7c261d5a2d1db4160bc22d1e60369b2c3880bc378bc02d1e56369b2b200169261b12261b16261b14261b13261b17261b1535809a3486641c07973312063285f22b80f831062b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x71d76071d74071d78469247071d73071d774592b21618330f1e5e11016b4412434318dc1101680f1db20f1db30f1e5f071d75071d56071d55071d570f1e55071b0f071b11420093071b10020010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x470ac3471685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x4b87974c876d4c87674c876c4b87944b87704abc0049805e4885cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4ef8894df88b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4f788a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x5812725785fc568105558d9c541b2e5196a9540c4f530039528024518ad850802b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x72402b71f20b70e4ac6fbd316a96f36a970c6fb0e66c198e6e64016d98e06c199a6b402c6a8b206a8b1069996e69997468efd267ce1266b69965c5db6404116380816245f461e44260924e5f12375e04ff5ddcfe5a0c595c6cf25a1b395bd3e05a1b3e5953e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x784cc77746fe764e3675ba3074c6be73802f738026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x9008c9900ae3900b048fa0fe8e05d08d005f8cc03d8b555a816eda8a5ab28989cc80b04784bbfe88643987d3dc8509e88605fa850df684bbff83505b825ad280b0467d31eb7d31107d30e47d4e95816caa7d4e6b80b69f80b04880b0497c80b27f007f790f827d4d337e53907d4d087c829c7b8c517a03c4790e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6a96866a8ac4920d4f918000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0151
