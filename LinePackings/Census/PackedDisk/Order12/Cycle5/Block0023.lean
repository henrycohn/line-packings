module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0023

private def images : List Nat := [
  0x1012309106aeae100ca82257795b551014309127b6f00204a3008c8ceae100905225769df40100a309127b6b0100c8742576957520182b38d0aad33010cc409548bef2201ca81848936f59d62365d2b718040104c419d69aeb00004a3008c8a66e0104e4299699e34128082329789e6e0088662912bbe342014e408d0ab6f210146611d69a6340088652216ab5f20104c42a9789df21200a34a97795b02014c408ce9d6f00104a332978a66e4d66375d6d8180401186b2848a3e339de236552b718043008e50910ab6f200948200d06d66e0008c408ce9aeb03004e511969a634011c2b315489d33100c861152bbe3410088619d69ae3404d276522f50804011c662848b46759d52765a2f5080401844441d6aadb22018a309127deb001a04409569bdb43080e511969a6341180e51110ab6f20100c408ce9aeb0008c4b39948a5730104c9215489df70012764e2f508040022364d2b718040104a719948a676000026115279d3100007545ed40804000008b08a79c69000037256d81804b808292910ab4efa008292910bb4ef3004e92216aacad0008292910ab4ef008c4a3152bbd3120142a30ceb4d3100894332295cece010505224d3bef4008d4232297de4a10092429e76d6d0000921220d5d5c6a5a6071848834ab1009633a935a62c75ea081848934ab4081784aad2adc6b566071848834ab20054332d14ae6e308148224d2aeee308127220d2aeb611816732692aeb00009011a4b6be88008d22228d7c6ca61014b2a271a66e0008e11a155b648008d0222576be8a30816442ad2ae6e11817652292ae6e100d422a4f6de089a477aadc601191b3aa081848934ab51017a49e71a62cbbaa081848934ab024759adc60119101015549e71a62c30816742ab2a66c9d2e071848834ab1181683aab2b648118177526b2b608abac081848934ab1101754aaf3b608008d222a977a62c75aa081848934abb526071848834abada6071848834ab03aa081848934ab0526071848834ab1181643a6b2b6b03081663a6b2a6341101442a4f3b6f00105633a6b4c68c00012229e71a62c01056442ad3be4a0026071848834ab22816a322919df2011521220dbd5c60101463a6919e2a008d6232698be8a00914229e78cecc51016a322919df2055c081848934abacec071848834abbd5c081848934ab201521220dbd5c6bce8071848834ab61016a3a6919e2a0114e11a15bb648008d622a917b648000941224f6ae0604e8071848834abb55c081848934ab756c081848934abb4e8071848834ab010145322919df200894332d14ae6e001c081848934ab0024071848834ab0000071848834ab,
  0x1046429969c5f4000483008a7c66c51012309106d6cebbea76ce2a200480184c411527deb00100a309106d66e3004e44a17595b415948200d06d66e12152200d06d6ce0288c408ce9d6f07008665a1558d331180822a977c66c01854411527b6f00184c411548bef23004e442d5595b21100a322577b6b0100ca84914795b79a6a765a2f508049c6c36552b71804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0xe0b8d071b18071b1a0d1328061b280c1ada061b240b8d3f05132f05132e0a0a8d0900b90800d7071b1905132c05132b061b29061b25051330061b2705132d0400f9038770020011010004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x1716b7061d8f071d8205169c061d8d071d80071d840516980516951716ec061d68071d5e051676071d7f071d830d1691071d5c16182e1208d20f1e61120ae9061d8e0c0ebc051697061d94061d9005169e11016c1500a6061d671209c8141987051672139972120b0a11016a0400780f1db50f1db610170a0f1e62071d8105169a051699061d95061d9105169f061d9305169d071d5d071d5b071d5f0516740516730516700f1e57061d69051677)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x1b133c1993371b076c18000c1a8005198767180005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x261d85261d8b291694261d89291692261d61261d6529166f261d86261d8a291693261d622d1db82d1db7211709308f832e89c52d1e6322169b231d96231d922216a02116c62116c520016d1f011a2f1d602216752e8ae82e88d02e8b082d1e582c80af2b8077261b1f261b1b261b22261b202a09b329132929132a28998327923c261b1c261b21251245249252231b2a231b2622133121135a2113592001441f00d81e92071d05f31c1361)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xb8d550b8cf40b8d5a231d88231d87231d8c4116963f1da03f1da23d16c83f1da13d16c73f1db93f1dba3d170b2e96b62e96eb231d64231d63231d66411671231b1e231b1d231b234012463f1b3b3f1b3c3d135c3e196b3d135b3c93403b1a7d261d7d261d7a261d79261d7b3a12b0261d59261d583989e6261d7e261d7c261d5a2d1db4160bc22d1e60369b2c3880bc378bc02d1e56369b2b200169261b12261b16261b14261b13261b17261b1535809a3486641c07973312063285f22b80f831062b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x71d76071d74071d78469247071d73071d774592b21618330f1e5e11016b4412434318dc1101680f1db20f1db30f1e5f071d75071d56071d55071d570f1e55071b0f071b11420093071b10020010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x470ac3471685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x4b87974c876d4c87674c876c4b87944b87704abc0049805e4885cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4ef8894df88b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4f788a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x5812725785fc568105558d9c541b2e5196a9540c4f530039528024518ad850802b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x72402b71f20b70e4ac6fbd316a96f36a970c6fb0e66c198e6e64016d98e06c199a6b402c6a8b206a8b1069996e69997468efd267ce1266b69965c5db6404116380816245f461e44260924e5f12375e04ff5ddcfe5a0c595c6cf25a1b395bd3e05a1b3e5953e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x784cc77746fe764e3675ba3074c6be73802f738026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x9008c9900ae3900b048fa0fe8e05d08d005f8cc03d8b555a816eda8a5ab28989cc80b04784bbfe88643987d3dc8509e88605fa850df684bbff83505b825ad280b0467d31eb7d31107d30e47d4e95816caa7d4e6b80b69f80b04880b0497c80b27f007f790f827d4d337e53907d4d087c829c7b8c517a03c4790e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6a96866a8ac4920d4f918000)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0023
