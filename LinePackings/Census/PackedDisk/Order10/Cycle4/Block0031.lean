module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0031

private def images : List Nat := [
  0x3384082da54cc04309915a5f2540041226d3bc482014f89db22020a930697180440a0a69df21208053e276cc044094f69e323010274cab8b1e38a66c011478014493069719239ae2e011876014493869818005120c1a5c6648ce012291ac4071a082b64a301847406b9200a010488b4ef79e4d8a40458c04128ce6cd3110144440ed9b9422024f49db048e4f8ac0669550120049b8ec828041226d3bdcc010d092c6901046549f14b1ed89e6a009059ad238b40679404121928bcea5408093c676a004819cc1a66a928480122e3b004719931a62a1215001a6d2bc4e440069acad6be279a802414025208e8cda6030ce012291ae0a2024f19da88ad239b4067944874c048b0ea008ce22a326a0024408c7cd660288083c676a00b48e2d019e5610c074c698aa6e2018938d70010d0129f34b00e2018938d703399300a2a2a004128d06cd2e83804349ab1a448019528bcad0018e228f140993338048a46b2014c11a704b9b279e2a009052015011a6e4b1c664c028a8a874004349ab1a4045098e3a670930ce012291ae6d79e2a00905935e78a8024140d79e2a009050008a11a2e4b0061208c7c573010ce129b14cc48548068b4af0308a11a704b9d02018938d72120048496d3bc041194c7c5330188c121f25c000730c22a22a730d0012691ac4042a062b66e028480122e3b004509913a66e2004a339b34c448012135b4ef638809a4e35c004119526bd310088a339336c00048deb019a520048649713bc80119526bd3101142332297c802411868ae6e40810718ab9b0488008a79db23080a440ad9ba06700486957230808838ab9b0c2021d32ae2c1180e448ad8a846031d02ae481180c938ab82040311487b670300447416d920403118a8be4800900335657c00f3b629011630246b8b80461c40311106ae6e100c4549ed820040298e1a606100867416d920c01118e4ae7011810428af9b180208ce5a6321100c520ef9c000208cc5a5f0019c0121a55c000111864ae2e100c4439ab8c9440424c1a5c600900229e76c18402a4e1a60650900232277c80402a0c1a5c61180e820ad929402090f69e3280900229e76ca2f3b6690116300082429a77c044029103b66e,
  0x4540489b4ef32040935e55c0c4009517a66c100ce22a326a0c01208c8cd6e30804441ab9b844019487b670100cc222705b8c20110e6ae327091001a6b2b446011c85b670118046392b9c046011914ae6e3100264e295b8c40098e8a5738008a1226d3bc0e30a4c2a62a030c2944a97a8c4009917a573138c082d256c8c2012136ad2e8090e0126c3a80f48e2b019a5008ce22a714b1b179e6a009058bd239ac06694c20120e6ad33619d0012691ad40230489bcf10008a1222d3bc44019107b573008cc22a6f4c444019524bdb053080944677a046011105b5f21180474d2b6c0c2011d36ad31100ce44a2d2ad02010ce8adb374c4801a2b2b4ce0088c8a573010464416d7c8ce010489b5704404a01a6d2bdd2330028a8a8600c274ca98a84e018889b57001ded8a40458c0e330028a8a81200433a6b6c0022298e4ce0601802232295b9e79b62901163408c0835657c8c040a0e2ae6c0104a419b09ba02301cb495b201802231e95c40e120068acad008c0721656c000309cc2a62a71802232295cc00309912a5ea74ccc00a2a2a04a010d09b5e8010c2839699b04a010c89b5f050880645277c9238be6b019a558e299b40679542201cc49e327404801a6b2b448010ce8adb30008053c676a142010c86be327426c598a810006129102b66e300485122c9b80233a082b64a01142930e98b802018887b57001048331717c802010c85b5f001046429af8c802231483be700088a6192e9c0020188a4bdb020048331717c802010ce4adb001046429f19b080732065c9028384801a6b2b44a0188c4c5f254880644677a004120cc9c5ea0080622a2f6a0807418a3cd022018e9a8f14084a010c86be32340022392b6c8480188a8bdb20088e628f192002231c65c248740cc00a6a2a048010d05b5f201046449af8a8060088e4adb002880644677a1238ae6e011873380264e292ac04309d35a62c2018a93869818483020d595f2010c2731698c840821c62ae6c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x24bd703111e092f74125ed0188910497c60e4db008b6b854116088aca110bc01c9ba0442ec022d9c12c6742217683936f06e1ec092f401650a024bd303112004ba9c078cd000af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x1297e4202f808d50f911974102108422a18804ca080bde1fb48e3d09ec7604b880be6102114202f9008b5c0e1033089f84113ef8227df844b491bd43a112d10225a28d2baf08968033c9906194f0c329d17e4a00dc6d05814e844b4615348a112d045391c09c2ad1294de202f70475d682d02d059d70202f883c8430731bf0d65fa19c6682c0530002af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x27131a1525102a4a393488e251120482318904639208c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x471f748d59b11408922168743491c858e6d06b3c2056683facd47dca28f587996dd353cde085b74c8eed4f1d60743905b05b7430e323a9bcc3c2dba6e6d5294d4d4d9a72ff33ad70644db0c5928185ac02f35905d2fb4b6eb29649c82b95f054c270a45fb1449d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x128a1bb256b764ad6ccb40cd92b5c30894161128cc2250d844a2b08942632544c42239844a3b08944604806be4a8978d4f1fd67b3facfebb4a68feb3f1fd67d3facf8b90e7934b4d2dd6d640ace87f59d8e416b9f729131649e8159dd02b3ca056785badaeb54db1679452b929a58127eb025214d8d9a9325152649eae4a6d583d9aa8a1254918ea6c6d14992826967d4d2cfc96920145819a85b6638c9009159f522b3f25a4762dba6c6abcd0b6e99a7e4033ac0d8720b68b6e869c64763798685b74e128a4e96dd344ee650675adcceb6b18b2512dbace9aba88b6eb226239b38c91c9691d4ba5ea16dd664a29106a71f12597fa4566c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x663a6ccf251598e9ab31d3867928ccc74dd98eb3b487b3682536cc75999e4a3b31d65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x4d2d1ecc74cdbf79a38d6746792849aba9198e993baf0471acd0cc74d19e4a1b7da9b6d2cf8da59f9b4b3eb6967f6d2cf6d04a69da1cf3ac10c4d2d1ce70b5198e86ba606c7385b49159d9ce16bb6968f6d2d1c720b51bb8d9b696866d2d0ee981cdce169b31d0c74c0e8e70b6122b353970f34d2d0ccc7591b575138d67971aceee12849bee3e33c9446d5d487581cce4169b771b46d5d46d86b01ac57c352f13)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xfe14f60aa4ec154376d2d34fb25221a94d3ec93f858a790852960e7dd3f853c82a9110240ccceb6bc008c77f0a84fc2721fc2a1bf09d07c1868fb2505f061e3dc1127917a8f52239e45f6bc4bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x4cc5ca99a31ec95aea2614eca0acd9647cd2a6e1e6329a4a9b85978faf2c8f8654dc31fd6873fad0c7dca4a5014949b24287646d0ec8d61d91c48639b92491c91ba8a44eb2489d678aa1d321add61d99ac7ebae8e21bf1aa95633525c474348766691659ce2a2e9c5519987666f132b8a23a28c3b336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x153095a961293f088aa31c2d3eec1a647bb2c8f7654dbcd1d9fba5c74949520e8ed00513109a114f521adaa8398747ebad9f94df3c2f72765e84e331487666654c2766c11a4d7115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0xaf3c8f5e7912ae3e656a06db32cd565717abcf2455c7ceb106f3080ab6c2d005707cb8e34455e78eab83da55c7caae0f955aa4e6b114f55c7d08103335508b5f80693f00d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x6429c2bdc7856b5201c77505ee375b5a055571f471f49be31668b2b8bb7b8f7ed6a3e38ee9fbdc7f98a09e31413be2827bb5a90375148ed6815d5c7d2b5a8fb75149af8b3c5f1679be2cef880599d3035b9c2df86c0c8e70b6eff8f25c717ac3653384ca29cb87a60c292b2b8c0e70b7302f245ff242b0b3f77b8e92d6a41c71a54be5d437b8cb6ae3e5de1a22bb3c756b5212ea2915ad02dab8fa773c6fae38bddbf2fcb6621355081ed6a3fda30ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x11c153f2a75be54a13b129af95284b2e3d9c3529b839f77072cfe3829be54eb68415e73f140b2a75c654a1481143393031b2606a4bc7cd7b8223070ba60e1744bc7cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x66430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x6d568cd69f69b55a37743d8688fb8d11f6fa23ee7447da688fb2d11f7fa23efb447e1688fbbd136ffaf5a335a7dceb4fb7de17c3ad6de35adbbe89b84d7ace7ba1ec7743d7ec839e58021ba215916008aee311edb82cda215956008b29b0f4daace7ad3eef643d76c87afd90f63b21ec36061eeb5b84d136efa26de35eb46eb4fc2d69f7dabc3d35012269c095ce1399a468bb44dbde85a2ecf84899f0357384e7e6852a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x6b4fb8e3822bad1593741cf71c10de5987bba1ebb925f0eb4fbfe3822dad1597880b37049cce1012bc1273f7e2956a00d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x3a63df74c7b0f1292de1277f8404b708097e98f83c20253a63de74c7aeee957bd31eef447d9e88fbaef1d6ddd301fa63dff4c7bdd136f88859b3a63d8f4c7afed15c4a6c3cd4d87aa9b0f6ec0333d60253a84d074c7c2e98f81d168239e11173408b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x160089794110580218b0044160088f94111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 0, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0031
