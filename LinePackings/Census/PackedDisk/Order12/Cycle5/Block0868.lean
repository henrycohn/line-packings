module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0868

private def images : List Nat := [
  0x916612aa79e33100d4522f2695f10114e30a68836f501013a392683563000d450a68695f100952301e4826ad035727d4c9810020008812a8c99e2f00914612ea79e33bce245500f6a0460119240ae682eaf008d4512ec9a62f0114e30ac8836b3bb570accc971002ab570b4cc97100212a46011cc4c6d5129860120e4ced512ac0230d34d5d0332820110a7de50342e0120927d14c34240120947d94c042a6121cd2ae7604a06121cd2aeb603ae23410b2b65480946011cc9a6b760904019d0baeb38a84c2026675ea935aa0230538bd4899015b392683563980d450ae8695f178952302e4826ad4466a7dc5561006a008812acc99e2f99017a2a22435e7a00d250ae8695f1b8950302a47266d13aa0240d75b6489a84e202a6836e9152e0230d34add0819820110ab3e92600d650aa879633a0952301e4826ed152e03488d5a60e72850202a6936e9719040098aa46d3b284c202267566971015b4126935637b572bd4c98100233ac20114c4c692a1013b3926835638005691aa8795ab332c20110a8be9261a0400948a3ed3339820110a8de92a3e2ab4c4961006351820110a7de5005aa23390b2b61215aa0238c95b612052e2448cd2ae0e152c0230d34add0339820110a9c6d4352c0128919a58e6284e2026685ea903a6a232c919e34151860120e4ae77359820110a8be9264e245580fa204603aa464d4919e3612146011cc8ced5935e8a5c5151006141060118a7de93341c20114c4ced46be28a5c535100615146011cc8a6775504c2022675a69bbe2aa4c4961006ab5e895c51510061410e302a465a6b01a0c23ab758d3314a040198e5a6b6ace245580f6a0460308e30a6885eab5584e20266836a90284e20266836a90309030aa893eeb1490e302e4646abb4e245500f6a04604e245500f6a0469808e30aa8836eb7009030aa8936ebb008e30a68836ab0008e30a68836ab0114811a0e9d6ed8a474bc98a200ce8a4759d98a200ce8a473bd18a200ce51012a59f148ced6100aa5a3348cef652ca20222449e7200c812a969c5ed9a46bad9cc200d00119450a2895de76101455a3348cef1008e342b2bb5692004e33274bc52b3ddf38d1481008c3c5f3bd1481008c509040198ebd67130814429f69c4ad3da6f8aa840090d3c66fb2a840090d3da2fa2a440090d30056712ac8cd2bb56647240b6c0c211814941b74acaf50904019d06deb30288cb522f38d3330812429f4bc4ad30810921b4bbcabbca8d819602392311808941b6aacaf11812441b6aacaf0185663a755953111815839769a4ad30815821b2bbcab5008811a50addaf008ca22292bb5f1100d2412eaa45ed,
  0x79e51bd1481008c010d450a686bef171ac20114c4c692010cc50aa87c6f348ef19d58e3008a48eb19d98e3008a61ac20110a8be92331c40094895e91339820110aa5e5050a86011cc8a677010cc50a68a3ef10188812a8c9c6ef12904019d06d6d323013b39268556312152301e4856edab570bccc9710021010e342f269575bb5e895451510060189040aaa93eed2018812a5489df7010d450a28936ef0089671aac8a66b79e938d9481008c89e899d98a1008e819c20114c4ced48be6ab5449610067b628a5c5351006201d2342f548d6d9d6245580f6a046122460118a7c6d501146122127b6f5129860120e9a6b712a86011cc8a67702a8612212795b700946011cc8a67533a04009486de93122040198e5ced40118811a0e9aeb7008ca232ceaa67134244009486bed5322440098a7c6d512244019d06aeb61009442aec99e2f0090c22ad479e33142c40198e5a67401a04009486be9303570accc9710020284c2022675669035e89545151006]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x163ebc153eba142dab0fc02f02cd7d13725b02ced80ddd9d0c5cd60b8a2002b23d12b57411b60810a5ed0fc02d02cd7f0eed3b02ced90ddd9e0c5cd70b8a2602b23e09402f02cf270a71bf07d81c02b2a609402d02cf2808ed3a07d81b02b2a7033beb02ce0606d3a0033bee02ce0706d399050a73050a74050df8033bec048df6033bf002ce3302ce34018df8000df6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x2007aa1f0a361e0ecc2007c71f0a3a1e0eca238a36238a3a22072a2207002206721f078d1f0b181f08e81f0af222069d1f078e1f0b191f08e91f0af3210b2e210b2f210b302007ab2007ac1b0fe21b0fe31b0fe41b107e1b107f1b10801f0a9d1f09da1e0ed91e0ec2210b42210b43210b442007c82007c91b0fef1b0ff01b0ff11b108b1b108c1b108d1f0a9e1f09db1e0ed81e0ec11b31381b31391b313a1e2d091e2cfc1b314f1b31501b31511e2d081d98431c4e3a1c4e391b2e751b2e76182a741b2e941b2e95182a731ad040194d94194dc5181a791ad0aa194d95194dc6181a78179975179974)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x260d55260c37260c56270afc270afb270b27270b26250ae827079927079825077f260d56250ae9260c5725078124008f24005f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x4a21dc34e3ed49e3f23a9b8433984a3a9887481eb33a9b934796c647946d46eceb3d352e451b2844acc84334733e21de42f3a03c1e60416f6d404854386ddc3fe7563d36333e2e573d351e3c1e322f36812f368037bebf37bebb3bcd313bce903bb1e13a98773a987b3a987e398ac7398acc386b2136a97c37beb336a97f35504234e3ec33983c33983e2e0e1e328d9530304f316ccc30306b2f367e2e0af92e07952b0d572b10d62d5f932c052d2b0c582a8f5b2935182802f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2e0af32e0aec2e0af22e078e2e07892e078d2e0af72e0792)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5ed0dc5dd34b5cd29e5bf3d35a55583d1a8f3d1a8e3d1a9a3d1a993d1a9859aca344acb94531a34531a24531a15817ff5817fe5818234c189b433eca4c21e043421e4e64aa57e12256e28956e2175073875574f350738a50738b43347454628f415f42415f7b3c1e5e3c1e5f3c1e613c1e623c1e634b995253e4b05250254ba6513c34333c34343c3eac52503d517239507389404857404856416f354f62fa3870fe4e64a94d735f386ddd4c1bc43d2c493d2c423d2c413d2af73d2af63d2afc3d2c2e3d2c3c3d2afb3d2c2d3d2c3b3d2c483d2afa3d2c2c3d2c3a3c1e2d3c1e2e3c1e3d3c1e3e3c1e424b9a5f3d2c1a3d2c184ba9f43d2c003d2bfe3c3e5337c2262f303a2f30372f30392f30362f303837c21737c21937c21137c21237c215),
      (96, 0x3aae303aae2b3aab2133a18733a18a33a1843aa1d33aa1d53aa1ce68b24968b24a68b2483d1d393d1d383d1d373aae3f3aae423aae3d6d1eb4691f1b6c95ec6b98286a1ec9691f134796c74796c8689da1689da2689da03d1a953d1a943d1aa43d1aa33d1aa2479470479475689c96689c9a689c9567ce2a3ab54f67ce293aab1b67ce256547393ab54e5246fd4ba6be6668ee65504b3d1d173d1d153d1d144ba6bc6668ef6550b64ba6af3aae433aae3e451c36451c35451c344ba9fc6668f86547363d1d0f3d1d0d3d1d0c4baa00452f59452f58646f4962d3cf61e0f660f4c25f5cf73d1a923d1a913d1a9f3d1a9e3d1a9d63661e62d3ce61e0f560f4415f5cfb3d2aff3d2afe3d2b043d2b033d2b02451b2a451b29451d96451d95451d94),
      (33, 0x4b99536ed14a52502652503e5818d06d11da4a3ad17267b47267bd4a21dd415f5d4b995153e4af52502452503c7167b27167bb7167c170c5406fd2c46fe76a4b9a6e6ecdb5524715524729581a686d138d6baa093aae2d3aae313aae353aae2c4b9a57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x9388f9920f4c3bccba922d629388fd920f4f3aa1c23aa1c590caf591dade90a7ad8f3d63386b2237c20c37c20e90a7af8f3d6537c20a8dbbe48c0dc12e0e1b8e83ab33a11b8c0dc8328da18081a18da64f8c20808b945b7167d38a1c7933a16a8c20818b945c33a16c8a1c7b89b01d8426c388e8983036a2876ecc865c8d85cd2085ce8385b12d2f30328426ce2f30312f302b2f302d2f302f2f30302f302c2f302e8382238204c88103d88081a78081a98081a67f9afa7416e37ed990516fa57d182c7c049a7b84077a846e790551780451779aef762ac9759ad07416dd292af32f301d73168a28026828026728026d28026c28026b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa364cfafd3d6a2e0faa167d0a5599bae62f9ade120a2e119a167cfa55f168da650acb38eabaeea8dbbe5a453b6354ff7355007aba8a7aa1bba33a1f133a1eb33a1f033a1efa9929933a1f533a1f43aa2f4a8159c33a16e33a17433a16d33a17333a17233a11d33a12333a11c33a12233a12133a17733a17b33a17a33a12533a12933a1283aa15f3aa1e3a7c9cba6d3dba2e11aa167cea554b78dbbe3a453a1354ff635500633a10b33a11133a10a33a11033a10f33a11533a11933a1183aa15c9e464da364d49cc5ffa2e126a167cba029349fa16833a16133a16533a16033a16433a1639b92759e45e39d49c99cc6019b9274762ada762ad9762ad89a3451996b14996dd296b48c96b45696b443986b2096b43d97ef4496b45395eccf9438ea),
      (10, 0xaa189a9a344d9a344e9a344f9a3450a99236b0215db0215eb0215fa811e4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0868
