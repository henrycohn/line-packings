module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1818

private def images : List Nat := [
  0x6115604dc811a151008c322577417403080a262674d6301154031c811a138a880a3ee2449a79510253ec0232270288093ea2441a78915604d88119d5110066594eaa6711100672990ba6b31100662aaeba6718a2cfa284d918048d2ef4284d918047d2ed9204b81804aba69b00878b142bc2a9700879b1428aad36101571848891960514e30912b228f9284d8180463880b266685563a4aef4284d8180472880b4d824522762880a46c2449e762880a46e2449e7a4aed8204b7180432040b368454e2f6d24fb09078a8809b2d1a00877a9026caefa09078a88032040a4ae4545ed32840b228464e2f618048090eb4a8a6080441a0aa4aee32040b4a84545ed31002532c8a3e33b1154031c811a1332040a364455a2f31002532c8951f132040942e4551ed138c0b42a464d2bb228a14a04019cd99156031c811a1532040a3644546ef310025328893ef1ac2ed909077a8808aa976101371848138c09c2a4626eb6ca978204b71804138c08de64626ab6caf58204b71804050c27c9a8895771100672990aa6761100662a6eaa636038904b2ab19e76ab989810179184a0308e4da6b19e349b2a9710178184a49194059ca11a134919603a0a11a558915405988119d3b0954400cd941c43100263a6ab45358aacc1510401a4f7a2ca1524401a0d3425770089ab1427d102936e034165900d020955732c8b3989810159184a71a179004da214460956400cfa4a049091450091b31c6b3269710158184a7008c140d4522560204a79a912b6f29d584726e0341632080642a906c9f6641c991017a184a63aa9810179184a42840b522464cef9808c138d452216808045190cb51f2059c9991833c68a03a09a91833ceca05e1569a4b2bd0204a1769a8b2bd027080441a4ab51b0a900253228b3cf3b9a15700899b142891930594e30914991d503150309164004a21a1663ab2a99d78004d921449b2d151014408ce6100255a28a3cf36a040b522454cef308044424ab51ae0288ca090fbca06a2acc1490401a0fba28a14a04019cda22ca14a04019cd11804742acb4d6892040a5de4544ed122179008fa2986a115205988119d1110066214eb5232110065224cb51f0008d041157951ec100ce2411462a561008e331568225461154059c811a131008c32916742549228a15e04019cd0115205188119d10008c138d2522140228a14a04019cd008045190ca49f0100cc23a14522561008a3221663ab20080441a0aa49ae1180463a6ab453502040a49e4544ed8b080b266675563ba88093ea2441a703ab72185162912ba880946a2435e725a3402988119d303ab32185662910ba040a49e4544ed,
  0x142b74008f92986ade0672e6023123452ca14a04019cd1008c51916a49f01008a41a16a49ae00916219d3532b0a490253ec02322722ad404588119d31008a41a4fb51b022ad4031c811a1340804a49eab44ed22a3604d88119d522a76031c811a159b880ba6a6835631008a41a4fa36f0a59ed9204b8180401a16209537328855a2c1510401a4f3008e80915bb64a1008a41a14936ee00912219d4532d022a3405988119d301194138d252216459ea1524401a0d00914219d6532702004851992a5a2e22a9205988119d10119633a0a12255b3880aa66683563a3080b262674d63a288093ee2441a7a5a2f4284d91804a2880946e2435e781a5770089ab142011d61315032254b28409d224624ef4080491a0aa5daea2040b49e4544ed11006831d2bad353100263acaa466990048240d6531d502046951b0bacaf1100662a6eb5531991d603150309144bab78100d9184aacad0335040094f1100673270b556973080b26625522795e0672ea0231237008c140d4522576de4682ea02392303aa9991833c6caa900263a6ab44e9b9a0d9004fa214401189742c35d646710026566ab44e901a0d909057d2ca011915090fb524665a7151014408ce1224fa0091b298611804742acb4d2b0560672e602312363935810179184a4b080a46e2549e76115603a0811a55100d02215573276100ce222d362a34]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x14b10014bfa014bcf04517d03baba06458e0591c504512803a112014b11014b0f021d3c014bf9001866)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x376ec027cf0e3771bc26ddd726ddcb3674d43576c025f06334f65033e19b32dd1931653631653727cf1930636b26dddc2f6dc52a38482a3a0627cf1b2e564426dddb2d61be2a38442a3a0427cf162cd8b426ddda2be0452a38702a3a1229b84829b83529b84729b834001c4e001c4f284d9c27cc1726dbd225ea9124cb1b23661f22b587213f1e122330213f1f213f32213f3322b584213f04122348213f051814521f2a2c1da8641f4bd32033491f4b1e1ee8ab10ae821dae7a1cb3491ba4641ba4621a1c2f1a1c33199485181453172d19170ec8170eeb16093d160a1f15b14710ae81121ca514274213e91c121c8011a79b11cae610ae7d10ae7c0f00ff0e048b0d82550c04c90902520b0b0b0a8a720902af088b93088b8f07015c07015e),
      (76, 0x40b938441c624d61c540b8514d61c63d5d7c40ba0940b8504c435a4b26b54b26ac284d3c4662a93771ab4570654a74d53d5d7949dff424cc194363cb486de747d1d7316570316571284db646630e45713825ea6924cc0b456e0d40b93940b93a441c64441c6341ef6741ef6840b85540b87841ef5f41ef603d5d7d3d5d7b40ba0b40ba1640b85440b8774363c64363c542e96241ef0540ba0a40ba1527cee53f623427cf0d3771be26ddd826ddcd3ef73d3ef73f25f1363ef73e33e1a132dd4f27cf0b3771bd26dde13ef73c3d5bb13cd5e23bdb3a3a71f439f73138cd5238cd9d27cee6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x563f2d6642e45dab595dab3b6590e0640f076390c262232d441c65616aca40b83c616afb3d5d7e40ba03441caa441c8730641040b83960e93b5f28975f2eaa5e33c15e33c25daf125daeb05c3b4b5b41e85a9feb5a9fd9591f111814bb58b0b457a91d58b0b758b0b957af8e563f2a5541e1549fbf4e0c2f538760538ace528c4e441c6151a43e51a44451a44551a446500c9f4f9f824f9f834f9f844e0bef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x8cf1028242d88bef988adbaf1223498242f0893761886668879c9e15b13d15ae7986907086906e8584cf0d82bb6c52d06c52d168bae568bae66c52e168baf76c52056c520668bb1e68bb1f83e36b84d6da0648880648897b99eb7b99ec6c52dd68bb0b83e30983e31012232f8242dd83e2ab8242d70649630648961223478242ef064fbf7f24468144548033e00646967f33bb0646980646957eb7e87eb31c7d03577c01ea7b9c317b9c337b9c327a29827a29097980f07980f1563f2b7643ee75303c72112d781e42772afa40b8667643f075303f6f8d377460826c6774735f2372112b7153f370612469a3ca69a3cb68a3176f8d3a6eccb56ecc946c66f16d5b436c66c26b53946710656ac33969a38f69a39069a3e869a3e968a353670fb7),
      (87, 0x563f2e9c745f9bec595634f29a9e51781e4470614640b86892ebf392ebf240ba115c3b4c99bcc09828165c23776c678596df8171542869a3d468a324563f2c6c677f6c67825634f1781e4370612b7a2f8a69afbc68af3768af3897dac296da726ecad869a3df68a33a86b0cf86b0cd68af7f68af805c3b4f5c3b4e95739693e4909467f193e48a5c237a5c237940b86176451775368d7536858ddbca486de9486de647d1e4487117456d5a8ddbff456e0e40b86340b89792ee3b92e9b292ee3a92e9b140ba1040ba2827cee7916ec726ddcc90f34d90f34c32ddf090f3a6456a438eedc5456afa8f5e018f5dfc8eedcc456ac98ddb422366208bef8d41f3c11223318242de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x5c3b4d5b3b4f5aa5345c2378)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc1e706af2567af2275ad1bf9ac6331abb7c4c1e818aabb8caaa42fa81633ac6365c0a99fbf67d1be299cbe2fd1b71deaa652b8b63ee9b5533ebdbee2bdb4d0ad1bfabc2600bc25b3bc25febc25fdaaa42ebb17c8a54539b93b9206458aba37afb92434b81d27b81d29a494d5a494d4a494dda494dba494daa494dca495e2a495e3b71de9ac6326b63ee8b567e7b43540b31179ad1bf5a2a295a2a298a2a297a2a296b3115db254e8abb9b6b1eefeabb9b5abb8ecad1bf6ac632babb7b3b0e813af25dcaea2ecad1bf8ac6330abb7b59f63f3aabb8daaa430a815eda8166ea99619a99661a816329d1cb89d1cba9d1cb99d1cbc9d1cbda0e7c0a0e7bea768f5a652baa2bb07a54538a49748a35f6fa2a334a15d50a0e7bf9f63fa9e2e729d1c8f),
      (3, 0xad1bf7ac632cabb7c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 2, 0, 2, 0, 2, 0, 4, 1] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xc29afb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 2, 0, 4, 1] 9 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 4, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 2, 0, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1818
