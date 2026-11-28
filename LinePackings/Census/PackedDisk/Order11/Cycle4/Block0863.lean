module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0863

private def images : List Nat := [
  0x7c6a0226676a84030973a3888834c0151cc2410a93e541220a3b08050090408d263a8230275731045440612eae81112680c25d66e2220d7d66022a076a042302ab8390464d8025606149487b004a38c2929107caa022a076a04201ab2411cc546357808999daa14c04ac0c26290f9891471810511801224e3020a230cea80488364a20a71019754bd849090c200d05ba913394400aad44a2662880155c894a065b6ae10089100d3a28907312683880121b592a0e32e74608044d58f4080489d528cd2023aa35b4d240a2fa28c0231424308034a0eaa671011953bd428091569812511ce20275628c2446067514204d2464a8f2004869e2aa31e8100913aa46012b2409cc54602451c60494462671011943bd4271a0a200556a24201a746111072cc014eae2214c8b8809a6ac3095199009ab1c234160855023366b2bc138d5844bce35c4804ce8c119cb12a4c300957a632409b583806595a684902055c4548804c68c119cb8900fac946121a01222c22a5479de813692800cb2c8ce51002a410d12e6033aa98b0803394400a7043584026ae808d25891061006aadd394520232835b8c254dc6012296544e8a88034d2ca0a15200ce5a66c342a40090d7c9466d402449f1510114808c90d6e344809d14c119c9346a20114f6c90063d0201227548548980453d336091261804abd5112a8e300928b12c9a4047506b81a334808ca0d6e300ce820409b08a13a64019898d1429c4803312fa2813588cea15b0409103008a7d64c1220c30095929e674c80121b58284ea900662e714c1027d64a3008c61a0a20055921e244186012af54848730c02560a930808ce8a3090f7d22244947610141218401a0e5cc54700cc9262a200486100683973819d240815611523314400a8e440066288014dc880806ac94473131638cb9d200120b161973a380241450a900672e6964c808d18a3090f7a04daca0032ca2a4c0663d7149240241023298ead04861006541d333288100917aa4c3394400ab044a557808a81da81524f011503b502619ca200548224ca4404548ef409c025606131489284861006941d4342a01224d7a893012ae3098a44054880ce92d2c248485100683994100d58208e62a42a44066492f51260251c613148800049b8c26291012a66011914d5c2012757190a646147891251d840008a7184893614008d25110c742b1abc04548ed40a347808a91da81024f011503b502,
  0x7891451012819921228a2020e33268130c023a0aa51911a66e200cb010103090c929e24428c2026b3384885584049c65808aa4102930cea41e022a434b0c24424a202ae33004555e8149868008a72046ac19233a8a20053821a24428e3024a231947a040244ea919d5510029b51033a90408136114022aae30a50434487288034e8c8808aa38c2935100115461852821c24394401a34648cca288014dc88090e61006acd71121ca200d493200229c811a12650045390234a2ca400472046929949808e408d0532901218401aae5cd319808ea8d6d31840ace086114fa99d040813611543314400a6e442024308034d6ea1802acd848214f819d550812611298cc046506b71a024288034dcca1802ac58472152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34520 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34521 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34522 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x1695d90b8ac581670402d2b631513b38a89d98504ef80b37b2059bd982cdec44e569e242e76059c0f888ca9c40359a201ad10f93d5870aa6824551e122a910d1a5e8602d682c1942042e05021702008b83028157c1225d308012303c6e041a24bc0b37af059bd682cdec0166f5c080ea703877d810b800085c02042dff011705008b82c045c12000277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34523 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (62, 0x4535c4020650114d4008a63c0444062d29ae169cef090f22c5a531e2d39c7100d9b0b482305a44062d23a81f10328f8818c40367c180bbe1694d90b4a65c045336244a0d1394c3091281c4891282d29ad1694c70b48808783ecc243c850114d588908984484c43a3c841118d90e4c7dc403568201aaa100d5c0806b044035842d39e0169ce48dcd46c5a73ba341f410e165d870b2e82459661c2c991a0fa3048b2d824745e341f281a0f928cc6de8301740180b340c05ab048b2dc607410301a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34524 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x2d20dc16906c0b483823124782d207c16903c0b48201691089543074a611c024484d28990313d21409e909e22433b27a4270b488385a441a4623ad260b529282fd49001fe070f0203878801088ec08447804223a01112080889080444800420d402106a810834c0441b40220db01106c9188da88c46d2451f6a0000e185023f886031a122a08091503848a8242811e6000190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34525 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x2b98978b8ac4914f67e57311d442d1321d78950ebc46855b0c36bb93118d7e46e2f60820cdf40321aa0115b0fe56902e3a14231ab1918d5888c6ac84635611b8be09ad9e6cc6360a7d4b333d83019e062d8c6360c76289d3a01311cc2f84e220746f5c03379e541b5ba20dadd0e4635fa35b3cb9a00cd8cc23fc640b9f318d821843340be15f45d254a2d0fc69688154b06f98573123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34526 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0xa6789643af121b5dc954ad5e83a3c8b17130a28d54f140cf329f201a4f8fb195d051cae82663717ec2ba0a22745a9930bc4e6d6e894d281a26178a0d6cf2c9729701ca65795d04c4e2189e5f09274ab3da14533048c463493184a4890341a007d51c33b88d01b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34527 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34528 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34529 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5b134b9b5aa09667f286d6a81231f3b118e75d9cbebcb33f9235afb82bcf3a19c7e126b58366693582ccfdd196ab222d2b70169d0bb086d9cd6c4eec826b557a5072bcf1e95e90ee2d2989169043b1da6558ed328c7699328a15a9450a8588a3726b627435b13a9ad89c97268446f5be536b5de918f9d4d6c4da6b626e35b1361ad6180ba4a9e5838431695b588909904484c639427f1121cc16880447263f05a1fb1610d8b8cce7dc5a73881c2c9a6041182c20845610448bf49605841090890c9961044a51321a5840de144c8357e9292b081bd11219d2f540b88c483246241716904e8b4826d6905f8b08464111b6c2c2119974fb88ba7dc35c9a102d89a556c4d32b484355841f92c2118d667f26b083f31121ccac211955e79ceaf3ce55643d1aa614cd57082ea98532),
      (25, 0x6b5f811124763209ae0449948af3c7d6b1c962bd21e9aa908c224caf1694c58b4e7198436f2180bb016904534c7dfd9cbeb8bf495f63b49b3397d757e9290d1809523120c0b482859cbe606b5f80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34530 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0xe41094712a923895495c4aa46e03d9b701ecd07c8c61c07b08db2132599dbd2ccede43e42dcdf37d96f9bed37cdf603e46cedd038c3306333605ab41a24c21f230c6d909787c85483e46c0d816b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34531 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 8, 6, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34532 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 8, 6, 4, 0, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x4505a92125f14e829f189b45d440bb6dd053fcb0816723120d0b4827e1c46a10d1f6982ad303a097116c4d27092f5274151fc1562fd5e79cd0a390d849f95c24bd55d45c80b337ee832af2c155f8a0416b101284b75171ebf95215da3c4cfc1b077d97653a0a7fdf290182d220f2311d73dc6909dc426ee621417310a13b87eddcc3f86e61fc4768f18bd44661ea17c0ee1f94790e513c06e39dc4eb6e627727313b9bb47895d45c96e82a0a2311d7b98850dcc3f8ae62774)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34533 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 6, 4, 0, 5, 5, 2, 1] 6 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x4642ed22e15c5170b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34534 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34535 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 8, 9, 6, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x26a45d935234a98a4204a82a5e463ebd2e234a918fb2cb88bb26e40c93127699a9a531ad9e6a644d36881abc989c9fcb8d29a584ed32a0b269410324987d964c3ebd240a32920512c8c7d7e402d1b1e0a2f8e851946c2a5e3a144b1b0b26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34536 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 8, 9, 6, 4, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34537 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 9, 6, 4, 0, 5, 5, 2, 1] 6 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1390a2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34538 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 9, 6, 4, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34539 : ∃ w, groupOk (mkPar 11 4) tab11 300 [9, 6, 4, 0, 5, 5, 2, 1] 9 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x13c095c9e04b3d105e76644d673c0d909e068950897ea842e0f3c0da7a0873b50438d27625c93c09939e04dbcf026967813553b12ff9d897ecf025f67813053b13319d89895043526781e75410fa29e07604ec4cb67e11793b12e19e04ca4f026e27625e93b12f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34540 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 5, 5, 2, 1] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34541 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 5, 2, 1] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34542 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34543 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34544 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34545 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34546 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34547 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34548 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34549 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34550 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34551 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34552 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34553 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34554 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34555 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34556 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34557 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x14e134ca60677d2c33be903f654600d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34558 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34559 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0863
