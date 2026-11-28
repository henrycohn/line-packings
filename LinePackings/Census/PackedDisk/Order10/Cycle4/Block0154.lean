module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0154

private def images : List Nat := [
  0x184e232514acce810026aa69011461222f6cc04708d04adb29c5834b80659480518487b6710104c54a0f3a59371e2a009058bced9a56400804520468ba6d100c4549af8a4023208a9c5ed6100a93a0919c02418047b22b0100a63a0919e5161dea0090512904019ed9c600311d26ac690389030a486ac80618488be6b000ed7a56400802410066ae2f0088e332514ac006008a19de80000a231c919c80518488bdb3000861222f6ad028008a3be4c40940230f19b880509123bdb09c1c81018451c04508cc4c66e33a00128ad9a404508ce4c66d008c4549317b5424008c3c66e13a06011aa9a4024008a3be2c00900230ef8ac48800ce2ae6c01182339335c04a400d02b66e748c4009aa8a66f6c5423008984d0a101c461e137204061147341c20112a9340a208d04cdaf50a40230f14b8061388c8cd2b13144019f09a412220468b96d2280c7424919c0e218488c9ab7018684c6b2a0025008c3c52e849c81018451c80618487c26b000c20112a7b4003004a2b5e9000697b14401880518486ba7171a00120ad92880608ce4cd704ac738b984019ed3ca2959002122040196c93c40311506cde9100c4441736bde91c64c51006024717b1440188a0498e82467008ca232714bd40111927c4e912904019ae9c40a1308e84d27121460122e9b440519128bcad14106011ec9acc8808045b26f80a40338ab4b002220ce8cd6d038c4009aa8a400111506bce900886649f14ac00220468b96d20146121f06cc00218487c1ab6100a944677a0c0209105b5f2008c44416d7c804508ce4cdb0000823392b6c080508ce4cdb0000020112a3b40000d2c01965000035b00641480309524bdb06100a9c4677a0c0209125b5f11008674dab4c480119917a57330810435e55cc02311125b5f102882440ed9b980238d092c69008c4549af4c58403a6938d701008884d6d3bc06111915a5f23080e82da54cc440214f89db320142440ed9b804508d04cdaf00082440ed5b800208d04adaf3005074d2b2b406111524bdb001002440ed5b880508d04cdaf0000a1018449c061208a9c5ed010061222f6acc01220e64d650184822a327b404018487c1ab2014811a2e9b4000204061147,
  0x9c6011aa8a404119d36ad31001840096879c000114f69c690104884d6d3bc001008c3bd2b70a60330a98a802700cc2a62a50980240e99bd6d1cd307100601882549317b5ed3c669590022018a9c4677a004138d09356930202435657cc4041a0d795730088674e295b48a0424c7246720182545277c80433a126ac69848c20112a7b60e3004a2b669945840096879e4c8808a19de8819c2011699b404331d092c6901142440ed9b9af3ca29590026ac734c1c401a291cdec5100614dc6011aa8a404608ce4ae70011823412b9bc02311935a62f0090453da78cc06700482b60a034f07a5640080b1c52e61006008ca232698bc48810066ae6f4ac6d9c1c401804518487b67151010931c919d440498e8246703220228677a0040414c7246703ced8a564008485008c3c66e12140238f19b404909103b56e011c684c6b6a04a6008e3a670341c0230699a9d3310026aa2923140120ef9c24f428408118771a60230698a8067008c1a62a03044019f05a4805399389c69008c474dab4c4805325179c6964dc40096889cce800482b64a00944645e74cc8a608064c26f0388600a286ac007118958cf10380c2291138e4d820407114763a60228678a26970d70019a5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6160 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6161 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x184580308d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6162 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6163 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6164 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6165 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x2549a0601be0ac47412a3f0180c702622c03297c0657a00c2ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6166 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6167 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2ea410500c409621e112dac2218403b090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6168 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1e07b43c5308743070d6398112db8221850671df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6169 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf1a281d39843968fc6c4e70d49d119293419c4746206f8b8a60163c022b26f852e3f874b6c1397d824270c44294880bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6170 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x78a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6171 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x818458fb08f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6172 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2ea3f0500c709622c452bd08a15710b08d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6173 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0xf05481e0af43c5831242a40d63a2452c188a15e91f1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6174 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf1a2f27388e4d68bc6c4e68d49cd1928fc47c458960638b8af71638fc2b271c52e3f124af71397d624271c44294080beb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6175 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x3c157078af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6176 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x818468fb090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6177 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6178 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6179 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6180 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x1960c030a900615e9571d1290548520af4a45831431d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6181 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6182 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0x8402a108065a0cea84095be812b74fd49c1d07b53eacd67a07b8f2d031d07b63b8400741edca18a09cb1793962f86ebc20e0dbd1b9a2b36d6e06a431cd152b99e3fe3247f4634354c15c79791162eb4c05bd0c4b398615c226)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6183 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x32a3006122a302274614e88ac29d1385ea1b09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6184 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (80, 0x64841cc908a9921020782316483de1e087c3c0eb8781c363a32cc44629888b3311d85623adec2225544a353040bf5116e0741ec9447ec3040b25fb092bd04d1740bdae5d493a0f887d59a4f4106ae5d443a0f8a7d59c17289f1a90c05ca24c7ea4e8c6e6a1d07c65b84947d59bcc686b2d710a5ae1feb3c4b4e58bf2894685128d2b014c15e14d2b23ce511faca23f5d5e14c2b238e55d36ea8baf94d4a62908b252116263152d444f1288ea650a8a09f716ce0dbb276a544d56ec6a4394d1526264ace33c7ca94172d2d26725119031a1ae60aea526ca1a4734848e68c91c91d23922a388ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6185 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6186 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x32984060f69571cc66060ecc0c29985b732b1df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6187 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6188 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6189 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x6a630ed30905a1856b3b0a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6190 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 12 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x3d01287a0270cc3f5198dd13cdac478cb08e62cdddeb5abb41d175c780e62cc9d013fb98b3b72e278e5c86dc58ee385f733837106e6865b91f5b792c86e47d4da6cf8bad6300ca530183cad80bfdb05af35f0b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6191 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x2227f0444fe2889d54f9463a33267ac10d4511e50a23ca9f28c64664d15656e6b0434a2adbec55b808b53dd156e2a2d4f7c55b828ab719133b822676fc113138893cf0fa97e1f530c3ea6386de28706e01ff4f726ab723521a068a9853256799e3994a0b8e969345288c618d0d233d6e6947619b4d971c1b822de85f0ad20611993c1f330822655023b92047713d932b811dc1023b7dec995402ce3383714ffa7bdfb4983792d73454c6fa5179f2ec43e5d867b2628f64c4db4d879c1b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6192 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x2628714c50d097a5af2c2b4258567cadb2e95b61f044c52535ba4a6b72935260a251b944a382c054a7c8b92ac8f55447f0288fe27c8b8eac8e664b4de48af149059c7133b922677118c54a5113cea23aa942a2f47a9bc3836fa9aadd0d48711a2a5f4c95a0678f55282e4a5a4cf4a231c63435128ec416f4308e685f1ad13a0f993c1132b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6193 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x15a29deb4535568a459c05ab595b76b2b6855a5d19c05c4a251bea2280a88fe13a0738bf612aa81d344cee1318a92a2279944754a85456a9811a7d59d4f40bf1f56833f40d26a42e4fd03818dcd35b84927d5a08c6869d1f293a3e51744cdf4e5890c44fe39e1d375129ad44794ce810ea894d27d5a469e5ae2b2b205faf91380b769861bd30c3a899dbd1127a274089ce02eea598654b30da9661fce02ea3eacf47a0538fab429fa0673521627e81b8c6e692dc2483ead08634346938de51f29539623f47ca368f94a51f28ca266f6e2c466047734e8119a0109b023b96845e7c08edd810ec0ef5b56801f0bbd6da9f4b9ede4b127d2eacf09625b80cd3a045e70179cdb1a39a61ef33ca8dc58a138b11b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6194 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6195 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x7e4a80fab4b9f569c3ead7a703ed4fab54dfe5e338166a7d5a6cfab5e1f92a53ead517cb320fc9559f56bb3ead4f7a8ea92c8df28946d3ead7ea23f7cfab55ab231b3f254e7d5af8fab555d9cafbcad977672c226771c11312b612808326b0fc94e1f56993ead40703f00e05a39f929e3ead307d5a7cfab609c0fbc3ead5b74a86ce05a11f569e3ead807e4a8cfab565ce3e93f2553705272dea51dbd4a6b7a183602382c046fbd93157b262ef64c58e07e1c0879ab61292ef5b8ce0a263bd6e477adce703f1ce05a69c144a77adc4ef5b99deb761c0fc577add56a78d8e05a5d44221a8843d68956ad12015a23ecb3188d65630ec646f20c9e5ae3bff5c6a72b8d1c5808ddaf31695c7812b8d50571a3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6196 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 7 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x182056701880e03100)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6197 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6198 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x18c2a230e532e30241c5e15b89c2a30e10b6170a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6199 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 2, 0, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x118110a3021e4604478fc4071f88063f102)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0154
