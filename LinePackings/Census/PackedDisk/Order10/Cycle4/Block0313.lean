module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0313

private def images : List Nat := [
  0x2314e9813030840311ca4c59203124044c253c0e4900c309519aa2403046725f28a04d019658a9e404c46624440322a99de8929e40444662402419c49c58a008c88126f53110939a22acc01100c7a22754844029e889db20410e688ab3000a79011119890004451a29639e0228523220d6008a148c883c44049ea49db083a602198a1226e4900c30951118136c1657a04404a2a61de8100d25208c83c8c72a408a046011c2519924420e9008662848300526388b821d2800866284812a402218e34040241c83364a0004e6188b8218e490123095103a002198a12091532604b8c2118106a1657c8c20410e515b330052638898acc0139902266b23e4c8812b3090f941a22acc02458e9812b308440494861df08808c34c4872d80238d31220b110127a1476c04890090530ce93d10688ab300023114e44593011423498e44048900ca8388c93608798aa101c0240cc1224b03d10688ab300403410e22a4d011861394884c00238cc1220b10090720cb93440321502324f74124030c254c00139862260b9c524030c253e2f490133094d201928a8ef4080411a0c5a5d21200472a276498e22a408a046201934b86b8180463a665c1028cd24030c253e2f490123094d008ce99131628c0121b02ae4e74d24030c254440229e83b65004524030c253e0e0094669512011d09996d40a696100e11a0b2398a9022811a4961011119cb8a58404c4672c8a63a604c0c201048919ab8380612a648a58e128067a1a58ca0e921a62a84050804831277488a932204b8c253248888af3010a941e22b4c033802541a54480a11a049a5cc0088c9992b74002011ca49d902018e999704080412a2c3a66e5124c8812e30802511864cdd00114c8812e309f151013119898cd4403046724041222a79e6c008cc9122f522515100c119c96454404c4672404121ea69e320220e688ab30208939a22acc093d440444662404119ca8a59293e28134065940222a668a58e00804621e754000439a22acc0001e81340659480709466491092810689e5418048a84c3224f122602414c3398e4901330951012423298e44002811464498e0105099969730004900c3094f010527a1a78a8007900a11989,
  0x11ec8812b30800889466950e50232689e5418520360832caf702706996540812208ca639100440a134c82bc40349e86962a0118a90a2f418402498a71e28100928a9877a00e9c1a659502008ce8124962989710123095103882519924415260082740c80408a609d241a697100c30951925c4030c254452400ca8388c0120a130c893806138905313202980209d03208a8b2604b8c2100c87a9a58c80471a029b50a100d26a9057c440341a8595f2300506b9055cc927b2204acc2449f0688ab3008c8ba604acc210092521877c0402298871e32100927a1476c04022a2861df204266789a54280242a6489d8e54a28788ad302487c1a22acc0028823498e4410a8c9e22b4c0019c460a715218971013309510118e8812b3098a98082740c80184e2414c4ce4a8a1e22b4c003886141486cc04708ca8351202a28788ad30002311ca8259272604030c254c097100c3095194584028c243c02999c44c58a84d0e3304022c40341c86c94484984028c243d8023a665c1020008e61970409927100a3091104184028c243d448b2604b8c210106712126298a710123091173204028c244c02411468498e531c4048c244552610103090f02984040c243d128a84c3008e100ca4121263a12438cc1008b0410e3304022c4023a064496c100c8811d25300c7100a3091101182329d044880131469a5d0200528b12b71880139864ae126114e98130309d09808662848100909190b731d09008662848009507188c9208014a2c525c67c910688ab3022c23a604acc22004e6194984804628523220f011ca130c8944c2049106956e30810439a55cd50921e22b4c03004c239499c00613a049a58a3004c239498cd13839a22acc01100a622277c8023110c83d529b9703340241406709048494c0118251a5043802329048cd8e849c8698aa10092532204b8c23004c2392b9c1840453338d6e600861394884d52622222bcc07100c4cce35c0023110c7c552100ca221cc94112541e22b4c000086131487440c24d2e1ae068b124048c253cc01114e8a5921180e5c1256c92c89013119cb7008251a4d441c462a408a0466008680a6f42948941e22b4c01100c8a9277c802322447c54c,
  0x24202891624ef0388a60a3241806131448cd2e600914cce35b94c9a2222bcc030052441a55b8402498a89de80308251a50439ab848cf0090530050439a55cc402494879db01008a622277ca6b740cd00905021f0688ab3000b740cd00905201934b8e35c0806393038d72010523410d5b80224a0672da801053838cb4b040549e8895a630212789a54284a03d11334b3010503390d5cc40449a67957000886821cb6c840521e6895b201053730cb4c40413a0c32d330088e999895c1848ba604acc29440a134c82bc02911468a58e9c40a134c82be447b2204acc200a6671229628409918879d50]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12520 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12521 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12522 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12523 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12524 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12525 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12526 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 5, 2, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12527 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12528 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12529 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12530 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x18b6d00ccc30183090170c40170c200c37c0030ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12531 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x45e24051e27045e23051e26049801045ac703cbf4035e0202c9bc024b4c03cbf5035e3602c9bb024b4b03cbec035c7f02c9be024b6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12532 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12533 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0xd08ce0c932b0c51be0b82160888960888950b12f70a93140a93170888990a93150888970a42d50a42e209b18709084d09084c07cee50888b408011907cee607425306b17e06b1210630a205f0ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12534 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (9, 0xfda280eca600eca610eca5f0f5e010df1cc0ec1ed0e549a0df10f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12535 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12536 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (67, 0x1c58e520df7a1c58e62058f81f9ba21f9b9e0ec1d11196b510d0de10cc421f0b371ae5841e92ab1e19431ddd880ec1c30a4b351d5a271cdf8c1c58de179b3e1212c8134a4f134a531b90c31b94a81b23eb1ae58f1341e51341e11a0c410df10e19f36d18da761916ec18e3aa13acc8165d6b165d6f182cfe179b0f1196e417295811144c16a9631212c41212d7134a45165161165166159c81159e041469331563ec14e5cf14693013a5d11341d712a5e31196e21220d90903e11196d511144a10dcd709b12d10337d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12537 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12538 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12539 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12540 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (85, 0x35a3a8291785355d2f355d302cc71b34d27e29178a2996f4341acf340f043224033392a2331b87331b8532a3e63047d721e5343223ee3223ed31d696311a312614b030ef89035cbd035cbe2403a8239c022332a03043ae21e4e82ff2a22614aa2f5c3f2eb31b2b12822e4aeb2e4aee2c47662dd2602d26f92917872cc72c2c47682b12872bc8702b12882acd542a0ce229178d2996f52918102918122880ed279299279298284ccc284c3b2518af035d03035d27035d2927929027929127929227929327516026c9d92614ad25ecc225ecc12518ae035cfe035d22035d2524b24e2403dc2220ca239c042332c92332d922c06521e4732212c221e48c217176)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12541 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (17, 0x35a3a9359dd0359a752e425735a33036df1c359d9435a3a0375900359dc9359a712ac45f2bc02a35a32b3758fe36df213618fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12542 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12543 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (54, 0x44dba73564f1421b3d455d823fc37b44dbac3a03ef44dba644dbaa3564f02de3d144546143c5a343c5a4432a2042a9ba421b0e41eb603a03fc4120d7409e0f409e17404cd23b0b013fccc33fd16c4045ce134a5e3fc37c3fc5a21341ec3f23d43565533ef3180df1cb3e73be3c8ae83d94b33c8c0d3d53783c8c0c3c12033b89ad3b0a873a08523a08373ac4fb3a085e3983fc39033039033e38b1923831c737f1c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12544 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12545 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12546 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x49d6b34896b349577149d6c74957354896af3fdd704692aa331b894c5ac54b9a183223f03223ef4baf054612d14a4a444612d23fd1684692a449d68a4896934b64d24ae92f134a55134a5a4957703fc59e1341e84a41d649d6a34957344896b24825e547d8554742d946a0724620c338b12a45b290)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12547 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12548 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x5107144897b53a03f04a41c25086cf4897b85020884897a84e03d44897ab4fc7734897b94897ad4f1b3e4692c8331b884c5ac64b9a193223eb3223ea4c9f734ec6a34e07e43a080d3a08384ec73c4ec6a448975d2dd2b74ca6ae4e07fe4e08204897564d8e6b4d41c846a0924ca6ad38b19045b2ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12549 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12550 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (45, 0x58d0eb58dce458d0ce58dcde58d0e658dce158d0c858dcd958d0ec58dce558d0cf58dcdf58d0e7584c4a55255b5524045587165523f154d6ed57d7395623aa54d6ec561a7653445e51e31d5757fd5259b851e32156d42756233151e31f55868055255a552402558c465523ec54d8c35448de539286534d5351e38f52d19d5259f65259f351e39a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12551 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12552 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12553 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12554 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (57, 0x1f9ada64c2cb640a5f5c25d163d6d063d6dd6142e26343a26142e16142e062c1105b56cd5d41155c25d25c25d75b56d662569a61f29b6142e76142e46142e561456460f0f5604b90604c28604c29604c30604c315f89ae5f42f15f45660523d65b56cf5b56dc5ec5d456c76056cee656cedd58cbcf56cee559c84d5d41195e49625dc2f35d41170df1a35cf0f75c25cf5c25d55bd2c45b56d55b56da5af2a35a006659711b59c3e1597142)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12555 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (96, 0x7c6ccf7bab3b775d1d775d1b7b2cca7a604f7aa9707a604e79a42565deda65ded9775cb716697c795c3978a04f65df0165e52e786cfc77ac7d775cb876dc38762f596a5cb2696d5475ec7b75641667a11874f45c65deaa65deb965dea965e4e7657340709311744c19744c24709310744c18744c237252e073ecca736b3b72d80e65de7b7252f0719f5765e4927053287148a87093297093277148a7709328704dbe704dbd6f92e06f2ccf6dec7d6d64256cacfc6e88ea6e29836dec7c6d64236cacfb6c133d6c133c6c133e6c133f6c13406c133b6bc6bf6b2d076b2d066a9d766a5cf16a5d156a5cef69f25869f257696d4b51e75868e10e682cf167a11967613d66b45966b45c65de5e65de6f65de5c65e46a66210965e489657321657366)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12556 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12557 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (80, 0x786cf4775df6786cf8775df78aece2775e311653a21653a08aeac98a6dbb775e3065e54e696d5a696d5789adbb896dbe65de9c88952b775c0c786cf565decd775c73882ce1775c7483530e6c13206c13226c13216c13236c132483530d6c131f834db8834db9834dbb834dba87ec756a5ce7696d4d682ce586aac9876e12682cee86ace2682cf7682cf3682cf8682cf486156085ece1682cf5852dbe65de53848d7984156283cd5c65e05665e45d65e45f834dbc675ada744c3282d6dd8249e881d6dc8148a4679ad2744c348089418007cd8003a27ff19d7f329b7e98187e98157ddf847e523b7ddf837d57037cf2a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12558 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12559 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (74, 0x786ceb74434c6ca25d6ca27b786ce6922ede7084bf7140646ca2616ca2696ca28a786cf018e3b490d91b786cea9167da1669888e9928786cfa91a75c8eaed074f45b1653da744cac744cb39168a1902de1902de44a490290d91a74436e90265c6c049c6c049b6c049d6b23036b22f56a9f0666b3b98f99757bab3a8f29697a604c8c1f768c1f748e99298e25948e25938c1f758b3371708d89744c7b744c8a72535b8d99588c26b0708dbd7148c4708dbe708e138d08ba8ca96d6caae56d64296caaed6c0df26c0df16c0df38c26b18c26af6a9d758bb2108b33d38b33d2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0313
