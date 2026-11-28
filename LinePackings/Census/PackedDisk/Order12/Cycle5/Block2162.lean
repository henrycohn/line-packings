module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2162

private def images : List Nat := [
  0x2026a732b138d37128c0a490475e0d2018a83ab338d3748dd79d5903008a95c4851010ab8cc53048810167d0d233840bd6045490d558049204cab8d05099630093aa5d0120c06d24475e0b50994300979a5d0120c0a4a0465dcb34040bc9046514f9504851010bb8cc340029d9c8a288c34802ac1c8b288c010c2ab1c892e1700984819ca9a6b733840ada045490d128c0bc9047560d33840bc2445510d3025050917695f4120c0bca04655cb5304871014bc8d01024871a146957753004a204ebc0d230102ac24a795b7101449228c89df7b3291011477c902b5191121479b880b51d3129874c08032002aca0ab308e14806b2150ab88c12154818179b08eb4293019cb1a58403046a288ebc11284ad5019cb1a5840308a818567d112028049204cab8d0652d3300891add010206a490e595b710106a4950695f70104ab38d2ab510a5e4f011476c10265a91011477c90275a93100893c58a859d5100893cd8a34a16508154b88c83804a48ccb2848a5dd3129874c080854d2610177a04a342572004d7d10a12254200cd5de0e349142004f8d94c33996100938d148342570090d7d14465257100913bd4844a970094f3c58485a550090d3bd4455848710146c8d012212200d75d5cc03ad511a0b2b6481aece4ce860119104aef22a871a62caa8049204cb38d004ad51220d2adc6b28049204ca38d0ba8049204ca38d01c68c4cec4019cba284861012b40cea484851010b38ccb28049204cab8d012154300978cd8ea484851010bb8cc12a48200d46de0e029c4408ccade1234112200577d14c0508a61852bc10e14112300977d14c1200695150b388c71ad0100954cd8a3221250817ab88c0284861012ac0ce0484851010ab8cc349d040817ab08a341d6408159b08a011cc408d5bae1233a50200576d10a33a16200556c90a53004a204eb40d230102b424a795b5011cc408d6aae1212912200d76d60e5504861012bc0ce10206a224e595b7a28049204cb38d0bbe4a3c6820118912006a4950b388c01848a3090bbd5203046a288eb411232002b4a0aa308e14806a2150b388c1215281817a308e0308a71854bc910028049204ca38d0a8e164add23008cb1e8a7c6440090d35440bba045490d35440bc1046494f35c029c1c8a288c93e8a3c6c201189028c2611c895e1535840aba045490d150c092204659cba1d569c5881008e502767119138d3514880a214675991702b611a13595a8550049204cb38d01a6cc8ce860114fbc8048204aa30ceac8048204ab30ce950048204ab30ceb48048204aa30ce048048204aa30ce15480bc1066494f15c807c9066515115880ac1066494f,
  0x348407d10465951010c2ad9c89360b009849da8a79e29ab6d01ae66011c9012376526f38d2b120808d94675593011027de8682e4d01102ade4672e0d0122abd1f348ced0122aa59f348ced009c69dab069569101447de8c9a62700a487d2f0595a7726d3011878d14285dd5100893cd8a356172004d7c90a0588e409533c594756d3100893c58a058d26284f2c514355d6408138b08a15d12200cd5d60e75596100933c54815d54818134b08e43e97009513cd8434dd6200556c10a15d10200d55cdcc15d54300914cd8e15e15200cb4cdcc059d5408cb2b612155d6200d34c58a34d96100917d148052d1611471a66e052573090d2ae0e8950facd563004c610409d946a3d1164ea9011c35de0615148818169b08e902066d2ee48d65936d501a0b1a5c40588a718546c9109c6a9011835ddc6b4669011835d5c601942ab888b4593659d5300891ae120104aac0d2bbd0d64e96100913bd4864e97100913bd48936970090f3c54404d94100913bd4815d123008f8d14c15510300977c94c14954300978a58e0120e408d5bae4d35dd0408159b08a3560e200576c90a15208200d25ddcc35510200577c94c0384661150bc9141a5d5bae0c200d27d0049204ab30d08a804a204cbb8d27d04851012bc0ccb5048610125c0ceb4d94100913bd48bd048610125c0ceacd96100913bd48bc84851010ab8cc48dd5bae0c200d248d96acdca200d0abc049204ab30d020237551f348ced8cecf011476d102011028de8692daface170090d3bd4448dd55de0c200d2bc68f011476c90254404a204cbb8d2b4e150090d3bd445444861014bc8cebbc049204aa30d0a3c049204ab30d054404a204cb38d2a3c4851012bc0cca1e4a7de040090da023722a6f38d2c9dc048204aa30ce1a68c8da460114fb54048204a930ce054048204a930ce9b2d1011477d102ac2d3019cb1a58495c048204aa30ce12080bd14674d91a48048204ab30cea284861012bc0ce202cc92a8919df0a5a4f011476c1022026ab399138d35bd24f011476c1022018ab3a7138d352022ab326f38d35010c29d9c86ae15010c2aba086ae57128c07d10485e4dbd1cb34a034b08058e174d5d23008c61a96100938bd4899eca7c6840090d3320e20055bc90a89e8a7de440090d9504851010b38cc3418e10093bd14879e4aade040090d9544851010b38cc942970090d3bd44922970094f3c584202aa8399338d37b42550090d3bd44]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (87, 0x12bb3e15bb5b15bb5c15bb5a12bb3c15c1eb15c1ec103c9812bb3d0cbcc70cbcbd0cbca312bb4009ce3f16f395103cc115a38915a38a15a38b15a3881425260cbcc50cbcbb0ea83014252709ce421368470ea83112bb3f09ce3e1162af103ccb0f24ed0ac7460ac7450ea8350d43380b30db0cbc780b30dc0b4e490b30dd0ac74409b0de06884906884e06884f0688500688550888560487e60487ea0487e4058b4d0487dc0487de06884d0688540487e90787fd0787fe0787ff06884a06885106884b06884c0688520688530487e70487e80487e5058b4e058b4c0487dd03806f03806c03806e03806d010c3f010c3e010c40010c4102071702071c02071d010c3b000714)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (81, 0x224d3c20ae8c224e9b37cd2a2231f520ae9d208ffe2210d0360ba420ae9120aea0209002360a7d2b403b2a3bf7355b3b33f1c024902f235393224e6c224d092231112b3de334bde333f3b2224e473205fb224e96224e4c224d34318c532231ec2230e530532d2f65bb1c89c42e71af1a5ab519d3561809b82d02972d00ab2c00802b41602a3d4526dc7611669429b3cb1f668e224e7b224d1821ae8e28b78f27a7a726dc77256de124af6823688f224e81224d1e21ae8920ae8f20ae9e2090001e52af1f668f1c898a1166951a5ab619d2211809b01782821e52ad1df5c41c898c1bf1061a5ab419d2201809b11782831780a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x20ae8b3a2cf83a0ebb3a2d143a0ee43909c439091c3a2d113a0edf3908b3491b3248ad6520b159209098208fff3a2cf73a0eb93a2d133a0ee339098c3909084718d745996445996546e51e46e4e246e520459aee445d5438b35527998a434d9133e4ed224d8d20ae9b208ffc224dbe20ae9c208ffd360a7f20b05920b05220b05320b05642ad9020904f3a2ce43a0ea339091d41a7253a0e9f3909093a2ce33a0ea239091b3fac663f8e3c4094143f8e3d3e13dd3d8e3020ae9320b05820b14e3a2cf03b0e3320ae8e20b05720b14d38b35038b35120ae9020ae9220aea220b05f20b15a2090502090992090043a2cf63a0eb83b2c633c8e333b26c53a2d123a0e9e3a0ee239098a39090539090638b35620ae9f20900120aea1209003360a7e),
      (34, 0x224d9c20ae8d20b14c3a2cf15330e55331f55331ec53311120ae8920b14b5416ea5416b45416b5533d30533dbe533db454168c533d6038b34e5264a84f6cf651723a5070ee4f6cf74ef3884deaec445d5038b34f4cc02a4b5d664af25a224d7a20ae8a224db6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 4 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x533d27533d29533d9e533dab533db6533dad533d57533d5821b057656d505ed5d866dda8656df44f6cf84ef36d445df1445d1a21b14d5b4c2d5b4c2e5b4c315b4c335b4c325b4c345b4c2f5b4c3021b14b642877642879642881633df2633df15c8a7d62c3c962c3c862c3c75a0d295982c31e52ae61f3705c8a7e60f1205f5bc55ede765a0d2b5982c45d485f5d485e5c8a7f5b50d75b50d65b50d85a0d2c5982c55416d25416d35416ab5416ac5416ad1e529158e86657a51356e7385546524593324593334596a14596a24596a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7cc3eb7dc2b109ad8b098f726b358e09cc96736ebd224ca509ad8d098f74224cc17cc38609ad4f09ad4d098f32098f307209547b090f71baeb633dc2633dc370bf1162c3d962c3e76f330262c3a5671ce971baec78cf3861f37670bf1278cf6261f3776f33037a6253671cee7925205d485c5d485d6b35b178cf665b50da69ae1e5b50d9671cf271baee09ccf977e03970bf1609ce5b1162ae76c3ff685c8309b0fc70bf0d09cc901162ad224ca209ad826d24e809ccff75d8726b35cd09ce61736ec574b2ef685c8409b1036b35cc09cc95736ec4224ca409ad8c098f73224cc009ad4e098f3172095371baed09ccf711669d70bf1509ce5911669c6f331a685c7f6eb0046d24eb09ccfd6ce88a6b35d009ce5f6aee5469ae22685c80673008),
      (96, 0x7cc50f9022f88f42b97a62557dbeda78b4187f9dfc71baf209ccf861f37d70bf1a09ce5a61f3818f42b6685c8609b0fb71baf009ccfa8ef3c070bf1809ce5c8d74aa76c3ef685c8b09b0fd70bf0f7cc3f47cc3ec7dc2b409ad8170bf0e09cc918cf39a224ca309ad838b1ac18ab4f88ab4f98ab4fb8ab4fa8ab4fc74b03d8ab4fd09b10589999088a33d88a33e88a33f88a33c098f7588a34188a340098f3487090a861b2d859f02098f338408ab839b0c839d6f839d707924cb78cf3c82e3976b35896b358878cf6781c0e7736ebc7cc50e809aed69ab177a62567dbed878b41b7f9df96d24c009ccfe6ce8776b359009ce60736ebf69ab12685c8709b1026d24bf09cd007ee89b6b358f09ce62736ebe74b03e685c8c09b1046b358d7cc3f3),
      (57, 0x71baef8abf378abf3870bf178abf3a8abf3b8abf398abf3c09b0fe88bb0e88bb0d88bb0f88bb1009ad846332a263323863323970bf198ac2f28ac2f36331258ac2f409b0fa5330e35331d95331e453310c961f3b9516f89516ba9516bb71baf1633dcd633dce70bf13533d2862c3da94bc6662c3e8533dac93168b633d6862c3a692bad678b41791971e71baea81b9307cc4e471baf378cf3961f38e70bf1470bf1078cf6381c0e861f392)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x9a87f09a87ef9c417578b3f878cf4878b3f99b486a992f8709cd2609ce8d972f8209b1de988b6f9710400990cc09ccb6222d5f9a8888220f47720a8009cd25972f5f994d2409ce8c972f6209b1dd988b6e9710290990cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 5 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xa29f1ea29f1da1a0baa1a0b9a086b9a086baa086bb9f86bc9e86879e86869e86819d8051)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xb23985a9ba59a9ba5ca73982a7112ca30cfda4b964a4b966a49109b10cbaa58cc0a58cc2a58cc1b08c08af0bcda68c00ae1e59adb48cac9305ab34ffa58ce7a49127a30d19a9ba3da9ba3ea9ba41aa1a76a9b9b2a89304a7396fa58c87a71119a30cfaa68bd6a4b94aa4b94ea58c86a490f4a30d13)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0xbb3572b9b9f1b427e4b80d1bba8c0eb9b9f2b9b9f3b42a6ab80d1da9ba3fa9ba40a9ba42a9b9b3a9b9b4b6273ca4b94ba4b94fa58c88a490f5a30d1f78b09566c44b38b3dc78b09666c44c38b3dd78b09766c44d38b3de78ae13b7330478ae14b73335b626e4b626e309ac982231a9222f6009ac9b2231ae222f63058988098e7a2210ac22102a7b099e360bb8b52e32b52e51b42a24b3099b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xcf556ecf556d66c45cd2d828d2d82ad2d826d2d825d1dd8a66dd84d0f73b445d93cf5564cf5566cf5567cf5565ce0a04ce0a0dce0a1166c43a66c41238b36766c43b66c41338b36966c43c66c41438b370cdcba8ccc9e9cdcba3cdcba4ccc9e31e51ff58e865cbdb53caf3bfc951f7c826fbc726f5c6bd75c6bd76c6bd775c89ec5c89ed5c89ee5982a15982a2c50234224e4e2230ebc48c54c3877120adcb2230d1c2a5a6208f96221074360ba52b41832a3d7426dc781166a9c1c3011f66a2224e7c224d1922312628b6eb27a6f626dc7933eecd432b8923687f224e82224d1f22312bc03dcb34bcab1166a8bcce44bfa7ffbe29edbde84bbcce453206123206182231aa2230c620aec82231af2230cb20aece20900d2210ad2210692c0088),
      (96, 0xe0401a5070ea4f6cfadef0f1e0370c445d5538b36f27995f434c6433e4df224d8e20aecc20900bdbca01e6a7f5e168c7224de3ccca66ccca59dfd44cd2da55e559a5e464e0e3e0f1dfd3cdd0f6dc445cf8e23bf5e153b4224e05224e32d7170fc71961e0401cdfd3ccdef244445cfcdd9253dc45da224e10dbc6f6da4cc5d9ad49d98f2cd80910208f94d727f2d69d1a20adc4d51589d520b13909c73909963909c620adcd20aec720adc938b36838b36a20aec920adca20adcc20add5208f9839099438b37120aecf20add320900e208f9520add4208f97d2d8335ed585d2d836d2d830d2da0cd2da06d2d82dd2d9fe66c45a60f0755ed58666ddaad478474f6cfdd3f81e445df2445d1b66c45bcf556ccf556bcf5570cf5572cf556fcf5571),
      (30, 0x4cb70de86c94e86c95224d4a20aec0ccca65ccca57ccca58d2da4dd2da52d2da4accca26d2da4638b365e464de4f6cfbe772585070f04f6cfcd3f81d4dead7445d5138b3664cc01b4b5c744af259224d7c20aec1c7195ee04017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x20af2c38afda38b3a338afdb38b3a520af2e38afde38b3a920af32209028b3099766c44438b3a266c44538b3a466c44638b3a8eb27d7eb27d2b626e22231a820af2d2231ad20af312090272210ab360bb7ea1933e9991fe9991eb3099a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xed1b85ec1ddfec1ddeb80d1ab9b9c4b9b9c5b42a69b80d1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa9ba4fa9b9b9a9b9bab6273da4b965a4b967a4910aa4b956a4b958a490fca30d26a9ba4aa9ba4ba9ba4ea9b9b7a9b9b8b6273ba4b955a4b957a490fba30d2570bf5578ceeed2d5f1d2d5ef78b26270bf5678ceeff57501445ca178b2636b35b578cef2cf5562cf556178b26678b08b78b08c78b08d71bb2478cdcccdcdde71bb2578cdcdcaf3be79252bc6bd71c6bd72f4317df4317eb626e5f3a720f3a722f3a6c870bf5409cc92f2e6ad224ca909ad866b35d209cc97736ec6224cad09ad8f098f7709ac9209ac94098e757b09a1a58cc5a58cb9a58cb8a58cb6a58cb59a87f89a87ee9a87edf18aadf03632f036339925aaa4b980a58ce8a49128a30d2878ce1578ce16c6bd6cef9b82ef9b84ee936509ccb8222d649a888c220f507b09a6),
      (5, 0xa9ba5aa9ba5ba9ba5da9ba4ca9ba4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 1, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 3, 1, 0, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 0, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2162
