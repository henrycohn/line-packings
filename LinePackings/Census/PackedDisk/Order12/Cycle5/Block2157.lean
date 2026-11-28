module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2157

private def images : List Nat := [
  0xbd151011834cdc67891251017ac0cc88914610175c8ce95a8f011434c586b008c920555b8d0a0912610175c0ce9091051017ab8ccbd24f011434c586bd56e1a66023227b8910510159b8cc7da91011434cd86b8912610155c0cea008a820579b0ce9de8c1a620229e7a5e4c1a620229e7008cc92897ab9105008c92055bb8d05008c92057ab8d05d6ee1a66023227a808a82057930ce9008a82057a30ce9091051015b38cc952ef011434c586331d310091bd14812215200cb9d9cc12a57300898d18e05993119c55d60805a91119855cdc8332d3100917d148a0910510179b8cca008c920575b8d0332911008fbc948142ab019c99d98433ad32004dac10a13ad3200c98d18a1225771811a288c12914300919d98e122153008fbc94c12a97300914cd8e341d52004dbc90a14112200cbad9cc0115261857ac10e342d52004d7c90a14257200cb4d5cc5091261017ac0ce00910510159b8cca5a4f011434c58655a91011834cdc601154718576c9100524f011434c58600912610155c0ce48ed1acd8a200ce48e71bd58a200ce48e71ad98a200ce48e919d98a200ce2028abc9f148ced48eb3badcc200d048d73bd5cc200d0bd64f011434c586add6e1a66023227b566c1a620229e7b4e8c1a620229e72024aaddf148ced7de91011434cd868dd53011834d5c675eac1a66022a273c6f46be440090b3bed26d6040090b3c5f46de440090b0124aa5ded38d310118ab522f38d330128ab322f38d330118ab3a7138d35ad96e1a66023227ada6c1a620229e79da8c1a620229e73b6f28be820114964cce20055bc10a3b6d07d642011491a6f17d6460114d94048200cbad9cc58e69bd5cc200d058e69ad9cc200d005a8f22a433b60870184acd3689c6b754d02004dbc90aa300471852b410b1bef24c6840198b7300481854bc90b95e8f011434c586552d1011834cdc655e91011834cdc6a5d51011834cdc65deae1a6602322734d911008fbd148155d3200c98d98a05d93119c55d60805e91119855cdc890144bd1f148ced0599122a833be4815d123008f8d14c90144addf148ced00144ac9f148ced0564f011434c58605551011834cdc613806920968d14d9d6cc1a620229e7ade6c1a620229e70566c1a620229e7b564f011434c586]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2120a24240148484d0813d31628da2c51b0409ea8813d21628d6204f4458a348b146a1628d0204f3c58a330b14651027a8204f4058a33948911211e944a3df058a690b14d11629a02c533cd02ff19c7dc2a4296548524ce3ed98bd00317a025c79e4b038393ad74255ab2548528859279521482163de46bdfc8d7c01489a32913484e3d889479f1090e52320724243608c81d1090cf1e24a42c4d68589ac88132d102658204cac703b80d89b3190be6205a6c40b3a8b1709162d8c2c5b14504e288169d102cee205a6840b3a081699102ce6262a3440b4b881672102d382059d840b4c0700d70d00f01602981c4b50389700517600a2ec4145d98407af0711fe0e23f8145cf828ba10517400a29dc0c0418086e7),
      (42, 0x108c5720967f3e23e0712628a90a69c498b2a429c62c348c5e821e87012e3cf6712634a90a79c498e317a045c79e8856d110adb821612042c5b8a90a610b20c215df846bdf8e8fbc9489a0291344423e18847c5109067211f7042407c848521090dd232070424348e13b01c27b8384ec26c9c28a44cf928eba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x573166a662d1548f913ad732a42a042c92d4d24ba885b64f115a46c6f0a45ba948b7629134a4e3d84848712688d34b19d44642d88c81d9090d5495a500222b12477f2288774716a88e2d551c4b3a286d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (29, 0x390bac7412d0e42eb5c04b33706d45e115ad03c3ca45b9948b7429133a423e11a87c236099d6c16e84642d5a880eb510a2685a6cce22b5947878389680517580a2eb58c4b33086d45e2816ba33b16c89a2c8d10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (74, 0x2b0ccb5627ec8221c7402dde34ccf454b4c7d9b86fb364e09956c14f2f82658738493e64927d545c2829c2753170a583b75389bda50c3344667a099265127f49f208904435a805bc5009d487332cfb3a7212727becf2f829dc305364e09923412fac829b8704c94a7d7d6c886359c24a13437ea649284b0635951bf527393e4d87648876e829d391f2d32098fb47a9068d4fe914a419957d6beafac880c32fac9321d3f63eb1f67d64a508c3b1f5961beb2467d655b04c4c2000473f8b787f16eefe2751f486b3290447d21c6f426f5e40473b00ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x3ead1d7d5a2166217e087ac5809c1af122efa3bcebc4df3e8edebb5adb763d6ec0458beccc88299db76b6aaec7c3ddad6ebb1eb9602702c048cc14cc8b95a89723c8ac048c5bad6d215a896eb5badd6d510ad75b91ec95e22c6bc48c578919b71eb6423c8adc7ae5789c0b71f0e423d92cc3cd59879bb30f3b661e70d02e8c12d1db30f47043bcec048bda866d825a7f04b442cc432c10f1bb30f45043b7ac04dfd809beaf137f5e2705f478dbe8f58)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x1821e8f043d160879ac10f39821e77043cde08865c110be060182fc336de85d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (29, 0x412d3eb310e9043c6ac04e15986d2c8138b9c2f0f545e16a8bc3af1384fa3c6b0c5a9618964d31f07a043108480a90909dce17859a27172c7c1e088740516a20a2d48144b26086d2c813918e34ff1075e618965)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xd81a7f9a27236c75e028965d81a818e3503588a2ac8c67)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2157
