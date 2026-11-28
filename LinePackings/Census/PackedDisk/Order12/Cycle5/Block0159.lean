module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0159

private def images : List Nat := [
  0x855237de4d51006bc880542ac7a467121d4200cb64ad09288085aac7a46701152408cf646f4a3d239c6cd5100693d238de8d5100683d23a5e4d51006a288084aec7a467122165100e33255011528204c33ad5011548204c33a773d5ed8de4b408048008a408cf652f31d5e985a4b618043204084a8ab3da590910200cd72eb69008a408cf646f5130c075a8a94525130c08da8a93d2531002a315095de9a3d2395e0d510068bd23a5e4d51006abd2395a0d5100682880ada4c7a4675c523acecf6100682880bca8c7a4675c5239de8f6100603d238d64d51006100cc8209253ef553080952ce8a4679c5235d6cf610069288085a8c7a4670288084a8c7a4670308054a8e8a467300487309455a33adde76ce09510020008a408cf64675110068215495ded100cc72092542f511804b3992a452b30804b3912855ab100cc82094549f7a890e200cb64af05008c408d174eb7331d410089546f26dde78564951002619d42004b442d26d5e785a495100250910200cd74ef430048b309453e33300487309654675619d62004b442b28008a408cf65a7550910200cd756768090e200cb652f26008a71852442f5a19d62004b43670819d64080c22a551d1e985e4b6180432040bc24aa3da51d2297de4b61804320407424aa5da5320409d9ca855a5130c09bacaa4525a808a8204c33ad39008a8204c33ad51ba69bd1903008a6d1e785e4951002789125101033297509126101033a9795de7542a56a040909105100e33297011526185043a978dde754aa56a0400308a408d174eb7bd5e7542656a040018485119775671628808da8893ce39008a8204c33ab7509126101033ab7bd5e7546656a040009105100e3325530804bd1d2441ab11006b49546452f11006b4114549ed30804b3a14449ab9d523646e55b8c011804b41d464d2b11804922167556d5008c9204e342b711006921566522f628809bac8a44e331002b39925522932040aba0a95da57808a9204c342b7b808a8204c33a75008cc9288e442b730804b31d2442ab0008a8204c33a7511006b3912542ad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x3ca430620910b1ab616356824585048b08070c360849a00c0480005a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x688420ac4a09e0f1c3810ba7479a0e8f33969495285ad85a50ecac4a1140f5a2b14462a3d00e042e1c085b380d90607998d82e5120059344204688404c0f32199613303cca5c5858b4a080accbe2d28645a5248b4a4c142d432d2884562500a0790940f63070ba04c83f80c02f92004c2224aa4117ac44e42889ca81e0f040e17d41c30d0e3c111c340038a41856749894aa911391222beb044e558dafad19161e2272845d3fa0ab1e6124e0c2271f00c04781807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (89, 0x58c373e17a27c307d0c61c2091c42b15f6562510f077a9587983810e2701b3ce03ae1c0aca38156c689164ac49e0a8eb03448c25624f8f077a1c079f3810c4701b2ce043a9c0acd381572827a90f07341c086f381590687e30f07171a1f9b3c1cce702180ac593158a252b171a7c3078f860e9c075f0b18ae163158243c09f0bd03e179e701b4c2c6ab058cf60b1aaa1633d0245748488d22d2880562c9cac57e1589452b171c56289854788048ae80911a0561e64243bf9c08723810e0701b40e03671c075d381596701d6ce05649c0ab738156a2ab464b4a2995893d151dd656287c5476416943f2b127e562880547891c07a0380f3c70218ce04309c06cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (53, 0x228ae54511968a1de8e04399c06d1380ebc702b30e055c29858c5038f08a2b81144630a8ef04515c28a231d143bba28778380f427021913c3361c06cd380eb49e19b4e05571c0ac74c380e8a2b9114465140f59450ef2702178e03649c075938158c702ab430c8786144b4515c48a2320a07902486ed4a2412186449242fa86145845160c8a2c0914581a28b05470e948a2c1114571a288c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0xd246bd7c2dfb88d895a0b56e41631b48d2b491a15f0b80cc363d682d3ac1655582cbaae799150fca349e72711b1cb416cdacf35388d875a0b54d646bda4f35388d915a0b64dc60e560b01369e8d6b2342d27a0d986ccb294ea582bf6687e218ce6d2c1601343f2a687e1cd0fca1a1f935f0ba8be174d7c2eb16962261234ac27a34b4b012f85c15c1b2cbe1755706d02d05a85a0b4c5a57b560b30ac16192d2cdc5a5878b4b3016965d573cca5a584d50fca969601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x4e05b39c0b6518363a502ea460d91940bad3816ae702d54f058c8c1b132816fe306c3ca05d39c0b4b38169a702d44e05a79a0b132c3656602dacb0da0961b2d281756502e0c90d8f940b8124366640023460e26880c831c1aae3070f450dea880c851017461802442009d582cc0a87e1e0cb0b2c1613813ccb027990b4af42c166e2d2c325a5984b4b2aaa1f882d2bf6fe0121f03aabd059776244cb059a0b4b17169668790eaaf218cdd8913ba0619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x581839af0b6ab83655682d2d68589582bd0a0585aa8e6d538642a70ba35037a9c470f2c15ed4c29d54e1905c47135286aba1244d46165e84913a48619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x3e0633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x9a0b3982167b102c5cd058bc20b3d82167e682c561059fc20c618218bb082da61062ec10c617c18eaf02d65e05adba0b1d6a1c9ed439f5c05d2b60d856c1ceae02df5a8742b60d836c1ce6d43a6598b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 2, 2, 1, 1, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1901677202c6e3059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0159
