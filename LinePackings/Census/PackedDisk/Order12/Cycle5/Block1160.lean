module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1160

private def images : List Nat := [
  0x2399650214408d2231d002ad23091464c8055a261228f20215730479d948201d3b30478d1480090f6d8d12ae92100d66bd14596336100aa5e6243e271008aacd0cb9e2f61277a28117a04610113aa8913dd8e0088e3510b849b6800954aef338daf0090fbd0c56ae5071010aad32bb46700917a188d5ca0e1010a610d5b3a1281012bad347b467011cbac0c36de487100cb552a8cce31011353087ad9d02381282d34bb46761276501d4408d02398a042a811a572020e608d3b2914201d6608d1a29122380cb4d2aa44e32400c7552ab4ce3009143118b941d671016aa57199c6d4080d7ceab2c4f7012179184d7d10a710155a67768cf123269ab80bbc0c2810175a6af68cf3011d58184dbc90a40044352ee8496d038934aeb138db7020537b6c789574710105a6b768cf3011cc11a145225703889ad9833ce2a70086132d442a3311815935e9bacb18008695d68a3da30090c21a967424b2326a03aa811a170120c11a565228f710169a57489c6d8100eaa57699c6d700868556895da3408159bdb73c4ab408166be74596271200aacdecb9e25009062315283ad5710154ae1338db71008a450cfb36504080f9d54589eec71189ac00bbc8c2012123098fa21567100b4cecd19e342327570157818488100b4d5cd19e76011d03099792154118126bd1759634038895d6071b6f27100b4d6cd19e71810154aef338daf011c2342aa44aed7008265aa854667611d3b2811a20467119580157918482326e02ad03091401206131d442ad3011c6132d242a9181009ab9833ceca710099d9833c68a710095c2471b6f41180d7a2cb2c6939b091b280fa2046611d650214408d27119002ad2309140120263aa855a67011c265a685522781015730479d94871013b30478d148300487b6d3895748d942451e0349a540806b35f2a2cb164c80552e6121f1120045566e65cf1b2a2fa20456c8c044542a5de0349a564c8075ea234169201d662851a4906010467559285d2a2020e62853b5106100d67c5146966a0119492851bbd0655a2fa20456c8c0201cca2851b4906011cca2851b4906a2ac2449e0341a5100869510e82db622a33b3009ab8c25466fb20456d0c00094694088a5dcc011909184eb510a011c25518644ad18a14fbd0456c8c09b095bb8095c0c2011c2532c644a9101202531c6452d32004cab8ca4de12030898de833be4a208089d54f89eec03093bd1478bd0284aeda20c57a84003893bc0cbab5028aac2451e0349a5300447560a626f201850acdcbba5843004474e0a626b76008254a8643ef13004e9d604626eb7008685e62436ab01850ab892ba58a546cfa20456c8c0,
  0x8890022a86732d3989002314683ad5208088d14f3cecc030899d9c35d60684acda20c57a840811ccb2813a204611010ab9893ceca1100e9d9893c68a5228fbc8456c0c054a8fba0456c0c0552cf920456c0c01100e9b1493c6d41100c8d9493be9202894bc84f6c10603895bc0cb6c9023080a7d9112b69230044651ca4ced001850ad9cb4cd84b118e80155918488b26402ace309141100e9b1553c6c8020548d94f3cd841100c8d9533be8823153b3809ac0c2100c45510c7da5023a0cb2813a2046231d6a281192046a312403aca11a133008244a0a6d2ce100c46514e8da48011cca2851bc906011d0309969215480044758cc5d6480090a610d6aba125090025246732d1200c2531c89d2d010086921507d2cc100868490e6de8a10086429928d2ce0118e81855bc90a011cc11a145225600044740cc5d6487114cb4009ac8c2b114ca38099c0c225a8c7015381848b312403a8a11a13951a685d6023923a08088d94f3cd8401a5071055b3148918145de0d1a5c4042a6111d242996a21e255a202326773124042ca11a55021e2552202326725151b30099b8c244a8dbc0455b8c09b12403aca11a1501850ab8974cd8a3004463a0a4ced530044651ca4c6d345e4dac0455b8c01100c8a9133bed41100a7d9113b6924080a7d8d12b692b3093ab8095c0c203a66112d0429949510dbc0455b8c0bc90dac0455b8c0b490dac0455b8c023aac50216408d201a4251208b31d5a214fbc8456c0c070044658ca4d6124514fbc8456c0c00490dac0455b8c00214fac8456c0c070044640ca4de549514fba0456c0c0a4a0db20c57a84073124042aa11a579b12403aaa11a17b312403a6a11a150312403a6a11a15100868214e6ca96100867410c5de5410086429907ca96300447410c5de54100c45220c7d25795e0da20c57a840a594f920456c0c00514f920456c0c004a0da20c57a84000044638ca4d61261014bc52a93ce38008234aea451ed0090a610d5b3a1223276501d4408d07118a042a811a57611c055a66122918100c7552ab4ce37100cb4d2aa44e39918075522342eb70082342aa44aed4080aacdecb9e2510086a2150936cf23133b380bac0c223236a280f92046730808552234aeb8008eaa57699c6d012095de471b5f4100d67c50b696757248085ea2349ab40806a5df092da5011c95d6071b6f21008cacd49b9e2f011d5b30479c54895e06451a0129e571135bc00b6c8c2201c95c2471b6f401048a19d66ca0bb4542451e0349a561133b380bac0c26248075a62342ab120045522e65a671200462a7075aa710111a28879d98e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xcf7bb0cf7ef0af2410d630a08f1cd08f1cc08eedf0cf7b80b6af20af24009e31208f3b807c28c063b9c05c1d704e6b504e6b204e73a03bb9c02631201428c0073b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x13e7cf13e7ce119da21274f311b24a0ff38a10e7bd0ff38b0eb44f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x1a67cd179ba819e8ee18b9111798991675051574a914f4c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x2977bb1c5f6928f1ee1c6f3027f7bd1c5f3a1d66b21c6edf26eaf22577b8245f3b245f3923f4f3221da21f738a22324a2167bd20344f1f738b1ef8671c71ee1d66b51c71cc1c71cd1b67ce1b67cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0x395da2395da3395e0e395e1037e68b3474fc3474a4336da73474fd336e8c38de1438de1034756234757237e68337e68935ee8c36f4fd34757c34756333753735f54b34757433754b32f57d31c52b2edda22f5e1430668b3066893066832ede0e2df5622ceda72df4a42cf5372df5632df57c2f5da32f5e102b74fc2b74fd2a6e8c2ede102b75722cee8c2df4fd2cf54b2b75742a754b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x4977de4977da48f57a48f57d46f7ef4777c646f7bb46f7bc45de1445de1041756241757242e68944f4fd41756343753741757443754b42e68340ee8c41757c40f54b3fc52b3ef54b3d757a3d757d3cf57c3b754b3af57a3af57d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x4bf7bb4bf7bc4a77bb4a77bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x6377da62f57a62f57d61f7bb61f7bc5ee68960f4fd5d75635d75745f75375f754b5ee6835cee8c5d757c5cf54b5bf7da5af5375af54b5977bb5977bc58757a58757d5166834ef57c576e8c57754b56757a55f57d54c52b53757452f7da5166894ff5374ef5635074fd4ff54b4ef5744d754b4c77bb4c77bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x27f7bb27f7bc2577ef2577bb74f7c62577bc6e75636e757473f56373f5747175377277da71754b7077da6ff7da6e757c6df54b6cf57a6cf57d6bf7de6a757a6bf7da6a757d685e1469668369668964f56264f57c65f53764f563685e10666e8c6774fd64f57266754b65f54b64f574)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x79f7bb7777ef7777bb7a77bb79f7bd78eaf27777b875f7ef75f7bb766af275f7b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x8df7d88df7da8cf5377a77bc28df3a8b77d38a757a89724088d68f8177d98177de8177da87f57a8677c675f7bc85df3b85df3984c75284c75184c75c84c75b84c74d83475181782683474d83475b82770e81782780f70e7f5da27f5e0e7de68b7c74a47b6da77ede147c75627de6837de6897c757c7c75637b7537)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x90f563925e1491f562925e1091f57290f57c8ff86428df697277d88972418e568f6bf7d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 2, 0, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xa0e30a9866899f74fd9ef7de94e2ff9bdda29d668b9bde0e9af4a499eda79c5da39af4fc9bde109af4fd99ee8c986683976e8c9677ef95f7c6934bee94e2f8934bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xc3a12cc79431c628d8c7943ac628d7c3a130c62f0ac62f09c3a12ec547aec43e8bc547a8c43e89c3a132c29e6fc12d31c12d30c0115fc01163c03a85c0117ec03a8cc01182bf0d65bb36e9bb3960b67017a7eedbb46ef8be7505bd9b27bd9b17ae55e6bccaaaa62e80bb309dba2cb5b92c9eba2cb4aaa918ba2cb3b92c9db85de49d4f28ae55e5b7dd83b66d3cb66d3ab5c20baacd3dae55e3b5beb0ad4840ac47b4ac47abaacb58aff04ab5beb5a7e9b8b46cbaaff04bb30292b30291ab037fb20518b068c0ae50c4a8e78cafefceb1c4dfb068bfafefd0aace9daab1f7ae55e4ad483ea62869ac47b2ab0380ab037daacbfdaaaa76a98b2aa8e7d5a7e926a62a5ea5ef58a46974a304e5a2852ea182e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0xc54805e6cd2ce52960c955cae2473be2473de45e1be34e9ae34e80c955cde2473ce16cd4d8b134d6eed1e067cedf64b9b85de39d4f27ae5613b7dd82cff824def1bfbccaa8ae561bae560dd1ceddac480dac4808d9dba6cff823ddf0f6ca7711dcf1f9db76d0ae50cfd7f382cff825cbdadfdaf696ca7710ae5617d9c4ceae560fac480ad9dc01d9c3dfd8907ad7f393d6f557d57550d4851dd3d5d39d4f2ad3d5d0d3d5d2d3d5d7d3d5cfd2c73fc955d3d1cf2ad0473fcff822cef70fcd5ae0cc7822cbdae0ca770fc955d7c955d2c955cfc80573)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xf0469df0469cc547b1c547bcefe8d8efe3baefe3b8ee73cfeda110ec3cecebde13e9608deae681e9609ae97054e9609de75183e8c150e8c14ee8c19be8c199e7375c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xc54751fc7826c5474dc5475bfd770efc7827fbf70ec54752fac751c5475cfac75bfac74dc788d7c788e1c5474ff558a0c5474bc54759f353e8f9f20af9f23bebde14f77562eae683eae689f7757cf77563f67537f85da2f85e0eeae68bf774a4f66da7c10f09c10f08f558ccf558cbf453bbf25e90f353eff25e92f14f7e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1160
