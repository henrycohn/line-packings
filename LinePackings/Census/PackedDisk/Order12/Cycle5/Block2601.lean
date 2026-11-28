module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2601

private def images : List Nat := [
  0x12ce3091454a0d95c02451e569e2a121440199574ed133a0810096a315212acc200d2821d564ef1510157184812ace200d49220d55a7161014408ce20131b328612a4f652f15101371848012b3b38cc5091020133b398612a91928efa5a00121a512a2c200d6921d533a0810097a3152a28f165a40121e575669610178184aa440454ae33bda8a30698de6033965619020115574ed164e3651015718483314400913b3a1512a6e200d6a220d75a69610158184a122ae3009692991bc40454aa33bda8b38696526034165bbc0454aa33b6083218400954b3e333494400910b51af3218400952a59f1552460090cb45e58490201a8ebada59186bbc1c8011957590201a0c9d5657410201a4cadd65558c0121f59c4ad7590201a0ca4d65a48c0121b1bbcab3218400952a3ed13428a10092b398975c40232ab49e71011358398255a678da8d2bd079a84085c40349a9aacafb22717a84da18047dc025526589d2c011f24094665a9120237a30ca121d3bd4402326b49e2f009b7819045524fadc4022a2999ded801b79184e22914702f58184c22912041a811a4475aab041a811a44756eb902f0408ca231d581a8c200569214f62a33b204e200d450a6c200d4441d76584022a2999df450acc200d2441d54c404652e33be4a81aac200569214fad84022a2999ded50ace200d444a0d50aae200d644a0d6dc024522579e6a502f2408cc23a15129c601192a5a2933a4810096a31513414400915bc9af12ad030092a31c9129c601194b46693414400915bb64f33102011538da8f03a4811a0cb556514184019d2bd56914184019d2baea904aee3090aa41a53310201157ace2f72404856e71adb2348801228b6ddf105a6c22a28a3ce39a9f1b204c200d4049c61220aa5da5348801228b6bef1b2404646671aeae6240474ea71aef0052061224ab3da50590233aac8cd6533a8810090b31539a404756e71adb03494400910bd1af03a6a232a685d239a40475aa71adb003a765118685523b29f1a204c200d23494400910bb68f8a40464ea71aeee1cdd74d5878a880122ce30092a299112ab030088b31d300a366114644a8f8a40465a671aeae15c8033a6d5d531a9acc200509214f3544022ac99c5ed158c0232af8cd2b34c4022a898dded8a9f7a204c200d20518455a2893ce31340685ea55a66e0544685da9595f20248cb4e2b19df478a37a2146011930240474ea71adb012c0675ea54ce2c029f1a204c200d215c8033aad5a67172404656633c6ca34c402328b4c6ef158c02326f8a6ab34c4022a898beed5cab76c0cf4080402404646671aeae14c803328b4c6ef12c06756654c6cc,
  0x3428a2004eb490d730699da86011517c404552e71a66c20271bd18a408ce409afbd24a200d073069ac2c6011538cc0453ee71a6ac9d404646e71a56e012f37184ca29101224c30094b414f93c04552e71a62c012f1618559290e1522c3009672152122ca200d283995122cc200d4941cb20237a31461224f012f2408ca63a1520233b31461228fbd402449e569e2a012f2408d463a0b1228a200d683993012f0408d4531d39196da5a02011c900a76711885522712af030092a31c981975959c20118920131a32c233a6b2013363ac2342ab201f7a2a461220d409f79514601191201f1b2a861224d65a3351015718482023662a861224f122ee30092a29912023362ac61228f12184019d78557395c025522579d2c628f375a801222500af461150449e7102f242a8e232279c404552e33bda8a3c0454ae33b6088bc04552e33b64800a7661150451e7012ae3091654a0d656335101771848adc02449e569e2a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x18cfc518cfc617cfbb0769be16298015ecf10769bb14302f13b06f1220ba0769b90769b811dc8210c8400f5ac50ebd5f0d4b0e0c5c8d0c5c8a0b84120a0f87098465084f2d0832c104266407651206691905a8990420bf03d95203d92a02836c010ac9000da0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x1a90141a90431a901719dbf819c3ca19dbf919c3cc17cfb919c3cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x36d1473ac98b393ac223d55f23d55e38a6771ede471edcd420d4e537d2d81edd6037d2da36cd9b35a5ce1cc7341cc73317c68717c68634165433b1a4322cc6312f18301f4b301f4c301f4a2f39f628c6c127d4fd27d4f92cb3c32c9e442ee1462dae592c9e392be0ab261c912a146b29ae5228c6c027d4fc262fbb259ef9243ec524421b23dfe723df9623df95213aae22b66e22b01f1eddde1ede5f1edcec213a7520df251f50cc20df2420df9d1edd7f1f50cb1edd801edd121db56a1dab331cd0b31cd0491cd0481b3a2a17cfbc17d05417cfba17d053)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1f560e4b5de34a4f234a4f271f56101edda61ccd494b5cee4335741ccd3f1ccd3e1f55e44b5ced3f36783cbebc48d61b48d60d4a4edd49d5d34a4f2a49d5ca1ccd3d48d5e33cbeb044291944291a4794b244291d4794bb44291c4429254429284794b3444bfe442a77444bff442a78424ab5422746444c02442a7b424ab7422749444c01442a7a46ebbc3d5c023d43e040ecda3d5c033d43e140ecd93e5af83bbdaf40ecee3d5c063d43e440eced3e5afa3bbdb245e2583d5c053d43e3444c03442a7c444c04442a7d43357342274a4163603d5c073d43e540ecdc3d5c083d43e63f366d3cbec63bbdb03d5bee3d43c03d5bef3d43c13e5aea3bbd2c3d5bf23d43c43e5aec3bbd2f3d5bf13d43c33d5bf33d43c53d5bf43d43c63cbeb93bbd2d),
      (96, 0x5af6ca5976cc5770fc53f71055dd3d3e59dd1edd3d1ede1c1edd3e1ede1d1edcb13d5ba91db5691ccb64444b631db57758ef96444b641db56643357743356917c95e1ccb5d17c95c1ccb5a1ccb5c1ccb594e6fd04e6fce5770ff56750a55de1e3d5bab4c366b3f36793cbec13cbec23f366c3cbec320d9da23dba63d5b7819db8954f8233d5b7919db8851f0f63e59c419db8c54f8223d5b7b19db8b53f70f3e59c619db811ede1b3d5b7a17c95b1ccb581ccb5719db8a52704a3d5b7c3cbeb43cbeb53cbeb620d9dc4d54f25075f94d54ef51f0fb4d54d55075f74d54ee4f75bc4d54d41edd3c4d54f117c95d1ccb5b4e6fcf4d54eb4c366a3f367623dd694b5e624a4ed94b5de44a4f281edda71f561123dd681f560f4b5e614a4ed44a4ed8),
      (42, 0x243ec323dbab444b59243ec263f50a444b5a243ec151f0ff42495c22b67961efce444b5d62b66b61efd042495e22b66c1ede1e444b5c20d9dd23dbaa20d9db23dba823dba93d5ba76077105ff8255770f95ef87a55de1d3d5ba851f0fc51f0fd5770f851f0f955dd3e3e59db5df6cc5cf7085770fd5b782555de1c3d5baa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x20d39620d39579537d20d37c7968a2784f30795396784f42784f4e1acb417b459b7a9b7717c5b47a987517c59d7a988020d2e320d2e2795392784f41784f4d17c54f7698411acd2320d3fa77c60c74d42d77c63d17c60976983a74d05c7546fa74d05b7245f76fe58867c5f77111f16d11f76d11f673c59173c58f73c5907245ec6fe56167c6b96d11bf6d11be6d11bd7111b07111b17111b2663ba5663ba4663ba9663ba870d33670d33570d34170d34067cfcd67c9856969556fe55a6953e26fe55c67cfcc67c98466245566245466245d66245c6e246a6e24686d12106d120f6411ed6411ec6411f96411f86c1d266b9cfd6b9d266a922165246065245f6953df68e55767d05a6953de68e55667d0596621056621046521096411c16411c0),
      (6, 0x7b459d20d37a7b45b4784f431ac7307c11b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7c1eeb3921f53921f03921f17aa15a7aa1e17aa15d81b44a8da96f81b44f81b4498da96e81b44d39212739211f39212039217039217139217994463e93541d9445d79353b19092b98cbc219445d69353b0929266913c0f78334378338d76a1f23921ed3921ee76a11476a1248fb43f8fb4469092b88fb4451aaee98dafb38caac78dafc28ea9101aaf8676a1768dafb48caac68b0dd96d11fa711e73711e74711e90711e916d11c239212539211c39211d39216d39216e3921778399f68214a9863be58399f88214aa89e1198899087f14208ae2f98399f78214ad89e0fa8899077f14238764cf8399f58214ac8626506d1219711ee87e9bee8412993921eb7e9bba8412358511fc8412368399f08214af81b44e8098557f14247e989a7d0608),
      (32, 0x7c1e787c1e767c1e777c1e937c1e947c1e9539212939212239212339217339217439217b20d3b71aa8a620d3b697e4bc8da96c96e7cf98e11f8da96b98e12097e4bb8da97396e7d095d3d58da97295d3d67833441aa8f478338e7c1eee7c1eea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0xa10b32a10b2fa10b30a10b37a10b38a10b3aa0313ca01082a03139a0107fa0313aa01080a03143a01087a03144a01088a03146a0108aa10b46a10b43a10b44a03153a0108fa03150a0108ca03151a0108da00fe6a00fe3a00fe4a00feba00feca00feea00ff3a00ff0a00ff1a02e78a02e769daa74a02e7d9fa742a02e7fa02e97a02e959daa739ecdbf9ecdc59d9a799ecdc79f996d9ecdc19ecdc09ecdc69d9a789a0ab49a07ad9a07ab9a07ac9a07b79a07b89a07b99bad039b8ed29bad099b8ed99bacfc9b8ec29bad0a9b8eda9bacfd9b8ec36624539b8ed39a07ca9a07c89a07c96411eb9b8ed19bad089b8ed89c98439b8ec19a0b01998a83998a9d9989da998aab9989e7998a8e998a84998a9e9989db998b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xa2862da28631)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 7, 7, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 6, 7, 7, 6, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xa5873aa58739a485ada3062ea30630a3059ea3059f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xa60aeba60b11a60738a60788)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0xad8ee8adad17ac87a7ad8ee0ad8ee5ad8ee6aea649adad15adad16ac8ab1ac8ab3ac8ab0ac87b4ac87b6ac87b3a99147a9914aa99148a9914ba99149ab1af0a9b9a3aab753a9b9a4a9b9a2a88d47a88d49a88d4ca88d4ea88d4ba88c5ba88c5da88c60a88c62a88c5fa7b76b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2601
