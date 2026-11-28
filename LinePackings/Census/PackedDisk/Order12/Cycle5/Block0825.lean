module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0825

private def images : List Nat := [
  0x12ce3090a941b595c02451ed3c544121440198e9da3433a081009462a5712acc200d043ab364ef15100e3091412ace200d2441b555a7161008119d520131b3282549e7652f15100e30912012b3b38ca1220d20133b3982552279acceade234b08012a2c200d243ab733a081009462a56aacd06de634b880756696101030956a440454ae77b502ab44885a477a880619020114e9da3464e365100e309143314400916742b212a6e200d4441b775a696101030954122ae3009253237bc40454aa77b502bbc486d6478a880bbc0454aa76c10232184009567c6753494400916a35f13218400954b3e3355246009168bcad8490201a975b4af9186bbc1c0232a97590201a13aacad7410201a55bacad558c0121f3895b47590201a149acada48c0121b77957032184009547da333428a100967313375c40232a93ce2a011358398ab4ce38da8d2bd135080685c40349b5595e8b22717a8543008c7dc02552713a584011f24094cb522720237a30c243a6bbd440232693c5ea009b78190aa49e5adc4022a333bda8801b7918445228f702f5818445224d041a811a4eb5565041a811a4eadd65902f0408c463aab81a8c20052429f762a33b204401a8f50a6c200c883af56584022a333be8850acc200c883ab34c404652e77c94281aac20052429f7ad84022a333bda850ace200c8941b550aae200c8941b76dc024522f3cd44502f2408c4742ad129c601194b453333a481009462a373414400917935f412ad03009463933129c6011968cd3534144009176c9f43310201151b51f203a4811a16aacad14184019d7aad3314184019d75d53304aee30914834ab33102011559c5f672404856e35b646348801228dbbe2a05a6c22a3479c699a9f1b204401a8d049c612214bb4ab348801228d7de2ab2404646635d5c66240474ea35de0605206122567b4ab0590233ab19acad33a881009662a719a404756e35b6063494400917a35f103a6a232b0ba4679a40475aa35b60603a7651190aa467b29f1a204401a4d34944009176d1f18a40464ea35ddc61cdd74d59151006122ce300945323312ab03009663a6900a3661148951e78a40465a635d5c615c8033a6baa62ca9acc20052429f13544022ad38bda8158c0232b19a56e34c4022a91bbda88a9f7a204401a4d0518455a3279c691340685eab4cdc40544685dab2be480248cb4e233be8a78a37a2140232670240474ea35b60612c0675ea99c584029f1a204401a4d15c8033aab4ce2c72404656678d94234c40232898ddea158c0232714d56e34c4022a917dda85cab76c0c81008e02404646635d5c614c80332898ddea12c06756698d984,
  0x1224c30096829f593c04552e34c586012f161852521d41522c3008e42a57122ca200d0732b3122cc200d28397520237a3142449e7012f2408cc742ab20233b3142451e7bd402449ed3c544012f2408cc741751228a200d073277012f0408ca63a759196da5a002392300a767118aa44e912af0300946393381975959c02312320131a32c674d632013363ac685563201f7a2a42441a7409f79514023227201f1b2a82449a765a335100e309142023662a82449e7122ee30094532332023362ac2451e712184019d0aae7695c025522f3a5846acd27dea34c08000af46114893cf1102f242a84644ef9c404552e77b502a3c0454ae76c1028bc04552e76c90200a7661148a3cf1012ae3090a941b7656335100e30916adc02449ed3c544]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x18cfc518cfc617cfbb0769be16298015ecf10769bb14302f13b06f1220ba0769b90769b811dc8210c8400f5ac50ebd5f0d4b0e0c5c8d0c5c8a0b84120a0f87098465084f2d0832c104266407651206691905a8990420bf03d95203d92a02836c010ac9000da0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x1a90141a90431a901719dbf819c3ca19dbf919c3cc17cfb919c3cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x36d1473ac98b393ac223d55f23d55e38a6771ede471edcd420d4e537d2d81edd6037d2da36cd9b35a5ce1cc7341cc73317c68717c68634165433b1a4322cc6312f18301f4b301f4c301f4a2f39f628c6c127d4fd27d4f92cb3c32c9e442ee1462dae592c9e392be0ab261c912a146b29ae5228c6c027d4fc262fbb259ef9243ec524421b23dfe723df9623df95213aae22b66e22b01f1eddde1ede5f1edcec213a7520df251f50cc20df2420df9d1edd7f1f50cb1edd801edd121db56a1dab331cd0b31cd0491cd0481b3a2a17cfbc17d05417cfba17d053)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1f560e4b5de34a4f234a4f271f56101edda61ccd494b5cee4335741ccd3f1ccd3e1f55e44b5ced3f36783cbebc48d61b48d60d4a4edd49d5d34a4f2a49d5ca1ccd3d48d5e33cbeb044291944291a4794b244291d4794bb44291c4429254429284794b3444bfe442a77444bff442a78424ab5422746444c02442a7b424ab7422749444c01442a7a46ebbc3d5c023d43e040ecda3d5c033d43e140ecd93e5af83bbdaf40ecee3d5c063d43e440eced3e5afa3bbdb245e2583d5c053d43e3444c03442a7c444c04442a7d43357342274a4163603d5c073d43e540ecdc3d5c083d43e63f366d3cbec63bbdb03d5bee3d43c03d5bef3d43c13e5aea3bbd2c3d5bf23d43c43e5aec3bbd2f3d5bf13d43c33d5bf33d43c53d5bf43d43c63cbeb93bbd2d),
      (96, 0x5af6ca5976cc5770fc53f71055dd3d3e59dd1edd3d1ede1c1edd3e1ede1d1edcb13d5ba91db5691ccb64444b631db57758ef96444b641db56643357743356917c95e1ccb5d17c95c1ccb5a1ccb5c1ccb594e6fd04e6fce5770ff56750a55de1e3d5bab4c366b3f36793cbec13cbec23f366c3cbec320d9da23dba63d5b7819db8954f8233d5b7919db8851f0f63e59c419db8c54f8223d5b7b19db8b53f70f3e59c619db811ede1b3d5b7a17c95b1ccb581ccb5719db8a52704a3d5b7c3cbeb43cbeb53cbeb620d9dc4d54f25075f94d54ef51f0fb4d54d55075f74d54ee4f75bc4d54d41edd3c4d54f117c95d1ccb5b4e6fcf4d54eb4c366a3f367623dd694b5e624a4ed94b5de44a4f281edda71f561123dd681f560f4b5e614a4ed44a4ed8),
      (42, 0x243ec323dbab444b59243ec263f50a444b5a243ec151f0ff42495c22b67961efce444b5d62b66b61efd042495e22b66c1ede1e444b5c20d9dd23dbaa20d9db23dba823dba93d5ba76077105ff8255770f95ef87a55de1d3d5ba851f0fc51f0fd5770f851f0f955dd3e3e59db5df6cc5cf7085770fd5b782555de1c3d5baa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x20d39620d39579537d20d37c7968a2784f30795396784f42784f4e1acb417b459b7a9b7717c5b47a987517c59d7a988020d2e320d2e2795392784f41784f4d17c54f7698411acd2320d3fa77c60c74d42d77c63d17c60976983a74d05c7546fa74d05b7245f76fe58867c5f77111f16d91f76d91f673459173458f7345907245ec6fe56167c6b96d91bf6d91be6d91bd7111b07111b17111b2663ba5663ba4663ba9663ba870533670533570534170534067cfcd67c9856969556fe55a6953e26fe55c67cfcc67c98466245566245466245d66245c6e246a6e24686d92106d920f6411ed6411ec6411f96411f86c1d266b9cfd6b9d266a922165a46065a45f6953df68e55767d05a6953de68e55667d05966210566210465a1096411c16411c0),
      (6, 0x7b459d20d37a7b45b4784f431ac7307c11b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7c1eeb3921f53921f03921f17aa15a7aa1e17aa15d81b44a8da96f81b44f81b4498da96e81b44d39212739211f39212039217039217139217994463e93541d9445d79353b19092b98cbc219445d69353b0929266913c0f78334378338d76a1f23921ed3921ee76a11476a1248fb43f8fb4469092b88fb4451aaee98dafb38caac78dafc28ea9101aaf8676a1768dafb48caac68b0dd96d91fa711e73711e74711e90711e916d91c239212539211c39211d39216d39216e3921778399f68214a9863be58399f88214aa8961198899087f14208ae2f98399f78214ad8960fa8899077f14238764cf8399f58214ac8626506d9219711ee87e9bee8412993921eb7e9bba8412358511fc8412368399f08214af81b44e8098557f14247e989a7d0608),
      (32, 0x7c1e787c1e767c1e777c1e937c1e947c1e9539212939212239212339217339217439217b20d3b71aa8a620d3b697e4bc8da96c96e7cf98e11f8da96b98e12097e4bb8da97396e7d095d3d58da97295d3d67833441aa8f478338e7c1eee7c1eea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0xa10b32a10b2fa10b30a10b37a10b38a10b3aa0313ca01082a03139a0107fa0313aa01080a03143a01087a03144a01088a03146a0108aa10b46a10b43a10b44a03153a0108fa03150a0108ca03151a0108da00fe6a00fe3a00fe4a00feba00feca00feea00ff3a00ff0a00ff1a02e78a02e769daa74a02e7d9fa742a02e7fa02e97a02e959daa739ecdbf9ecdc59d9a799ecdc79f996d9ecdc19ecdc09ecdc69d9a789a0ab49a07ad9a07ab9a07ac9a07b79a07b89a07b99bad039b8ed29bad099b8ed99bacfc9b8ec29bad0a9b8eda9bacfd9b8ec36624539b8ed39a07ca9a07c89a07c96411eb9b8ed19bad089b8ed89c98439b8ec19a0b01998a83998a9d9989da998aab9989e7998a8e998a84998a9e9989db998b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 5, 5, 4, 3, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xa2862da28631)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 5, 4, 3, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 5, 5, 4, 3, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xa5873aa58739a485ada3062ea30630a3059ea3059f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0825
