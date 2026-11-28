module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2499

private def images : List Nat := [
  0x8d9e022a876c90210095820cab31d3100d3b28888399541a1650812ab88c0094f9190465a9185aa01224d3bd44856e01224d3bd4484ae01228d3bd44045e022a876c90201a0a2004e6c914042a01224d3bd4412246011507de8c80815b49066114f8091671812a288c4095681812a308e1224401a0a6d6ce14244019c85d6cc619ca20056ac11261a0a2004ebc914819d240815b308a0090a200d09b9945009682055930ce7da2022a834cd86751834cee022a275091461017940ce7809692054530d0a42e022a477b50201857aba045224d510117d2c81199301a17a28447490d610114cece30954710134d59030956510177c68c30912610178cd4e30914510177d24c30910920567d1503008c610178d14e309125100f8da8c30912a20517d9523008c9204fbd1503008c14aee200c86ae1503ad2408c46560b142ec200c892dd5a10117d94811993a10177c94c30910b100f8d14c30912a100fbc94c309109009682054530cea00979204a638d0889166100aa48ce15aa4019d05a66c352c20114c8be4895a2012a8f3a584a89166100a940ceb09146100a940cea09166100a940ceb89146100a940ce232d24080aa38d0009146100a940ce152260118a4cece95de40090d3c68a342ea2004e6c914a28538d9883008e959e01228d3c5445091661014940ce15a04019c85ce8c70092bc0d5628485009792054638d07809792054530d08900fbd14c309129009782054530ceb809582052530ce79017ac948119910009582052530ce79015bc94c30910a809682052530ce01856611ca922157d2e022a434c586656434c6e0229e78cae022a877b502118176ca08511d5509167100ca48d07cae022a876c1025009682052a30ce500979204cab8d0a00978204a9b0ce900958204ab30ce652c2011513be48780969204aa30d01224c300977c5541220c30096abd52b4a2033a8b1a58433ad4408109b08a14a8e200c86ae179d22033acb1a584342ea2004eab5121424c200c8a2dd71224e200caa3617980968204aa30cea00968204a930cea80968204a930ceada601220d2adc612a96818089308e011567184ca4910000948204a930ce1220c200d55cdd6332c8100917d15233aca200556c112652e2011513be4812a8e300914cd9633ac4009136d60ab00948204a930ceb49e022a876c10285aa40090d3be4a84ae40090d3be8a6522022ac77c9028526033acb1a5848d1e022ac76c902342ca2004e6c9141424c200c85ddd565a66011c91aeb05091661012ac0ce852e01224d3bd44331c8100909d954332c81008e8d1525091461012b40ce900968204aa30ce0115461852b410e,
  0x980977184ca291064e2022ac77d10269a1640812ab88a78817a2146811930566e2313689c6b98815b41066114fa8817921467119169a1440812b388a90090408cab31d5700978184ca291269815bca02511c9a3e22459479b080041a811a57595f48566033acb1a58414ae401a0d5a6ae142a4019d75a66cb45e022a876c902a8051b30869214f332c8100938bd54342e4009156be4a12a6e300948a59633288100968bd52142e4019d25a6ac12a66011968a6ae34ae01228d7c54404e2a232c919df498057a30868214f051a612256795709090a200d0b399401150309147b6560114e30912ab6161228c300927c5561224c30090bbd5412ace30088a4593700968184ca2912029943090474ed1100d68208ea3152008d25110cb3a1570057ab086921519de2033a8b1a584ace2033acb1a5849da2033a8b1a58410096820caa31d33224c20050bbd54100d7a288883993200d69284ca3910009166114684a8f41a1450812b388c00957819046524f0526233acb2b608a090c200d09add6055e454ae71a62c05a624428d2adc605e2464aa919dea019d2408158b08a0090c200d09add4a1a0a2004ebb51203e24552e71a66c919d440810b308a04e24652e919dea019d4408109b08a019d240810a308a04ea233acb2b608a80967184c92910b00947184c9291005662442cd2adc6a8956818089308e98057ab0868214f980967184ca291004e24656e919dea000559b0868214f000947184c9291000954818089308ea5de022a476c102b51e022a476c10275a62011893c68a01a4c5090f2c6961224401a0d5d6ce619ca20055bc11244ae012a8f3c58412204019d55cecc13aca200d34c59403aa811a0b2b6f213ac4019934c68a5090c200d2ac1d6b8055930868214fa00967184c92910100d79208e8b15415a20332897c944342e01224d7d144051e022a476c10212a86011914cece10093b38c8a299114e20332c97d14434ae20114f6d608042a40090d3be4a14ae60114f4c68c959e2451478b0801290e300928d19695a22551874b88085a6033a8b1a584819d4408179b08a1224c300907d1568dde022a876c902]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 7, 5, 0, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 7, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 7, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 5, 0, 7, 6, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x15149c0f17720f17730f17a30f17a50f17a41492650f17890f17880c3e981492751645e30649c912c60115127714925605991513190e12c6001192021092de0f17980e940a0d97710c3e95062703064aa80627040b473f0627020a1e2b0a1e2d0a1e2c0a1e310a1e2a0a1e2f09a8a9082af707e808064aaf06495206270f05947205947005947305946f05947105946e041ca503149d0227420193f00005bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x1967e1b92e71b92e51b92e61b92e4268c3d2587150249560193e5244533024aa4233b042243fd21453b21453c21453a06270920a4fb1f32eb1e68a8024aab02494e0227081092dc1d93011d93021c92dd1b92e31b92e21a759e19d3311808b31780d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x279ad9279ad8279ad2279ab1279ab2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x626c90226c42bbce20626dc0626dd2825042a97432993c62993c70193a201939d01939c01967d0627270193e702271d0193e606273729940706273829940828250c0193f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 5, 0, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x2c92ef2c92f02c92f12c92ed2c92ee2c92f72c92f82c92f9303b162c93160649432c93172145622c93180249402c931402493f2c93152fbe0b2e59852c968c2d17462c931c0649472c931d0594632c931e041ca02c93092c940e2c93392c933a2c933b2c930c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 5, 0, 7, 6, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x333bc231870f32871a318680)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x2e5ab51808ce3d4e1d3cbd303997973b9c9f3b9c9b3a8b093997a134948e3894c43894c538949937140934947d34947a34947c34947934948c34948d34948b36810434940e35874a3496a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x4e37374e373c4e37404d31774c225c482734482735482736268c3c2587163f4b4a3f29043f4bc93f4bca233b052243fe4be3113f4bdd3f4b283f2a3820a4fc1f32ec1e68a93f4be13f4b2a3f2a3c4827264a27704a276f49271e48272447271c46f61819d33218091c45023c449eb2439c6d0a1e510a1e3b0a1e3d0a1e3c0a1e410a1e3a0a1e3f42a8ac082afc415ef53f4be33f4b2c3f2a40409c98409c96409c99409c93409c97409c92041ca303149e3f2a743e1f90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x3f2a1c4fbc793f28103f280f3f280e3f28013f28024fbd033f287a3f28823f2a623f28913f28903f288f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3f27d63f27da3f27dc303b1a3f27853f4ad63f27843f4ad53f27833f4adc3f278d3f4adb3f278c30234e30234d645b332e5ac13cbd602d174a2d17473f4ae43f2797409c8e409c8d041ca23f27f33f49fb233b00303b18303b17233b0160df723f499d233aff60df703f499c20a4c760da573f49a320a4fa60da563f49a263171530234c30234b61ca6662d44c61ca5960da552e59a55f8cec5e91345d89115c0f4a5b8f7c5a8cfe5911525911565a8cfc591151591155580f65303b1957422356ab22552b18552e235417a2538781528c57528c5650959739965239965139965a3996595095d4538753528c4c528c4b39965c51874c3f277050947a3d4e1c3f27533994c03d4e1b3f27523994bf30234f30235050947e3d4e193d4e1a3cbdb4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 8, 5, 0, 7, 6, 4, 1] 4 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x688e9e6726c56987fe698abd698800688e5d5095d067271e509479669b2d34933b34933934933a34933834930c651f2a651f29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 8, 5, 0, 7, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x2c93012c93452c93472c93462c94272c96b52c96ea3192dd6a93112c948c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 8, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 7, 8, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 7, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 5, 0, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 8, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 5, 0, 7, 6, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9be12612c5ff84e7cb82293415126e9a53b29994b99994c76e940f7a99067a99057899f312c5fd98e4ba8229331192019745d86e942f6e94919608d0960ae8960b0895ad31958f099408d7930df59298d59113118e9f1a9009898f05fa8e92718d01038c8df58b8b728a06648912078880f98785f386a91272a79886a91386a91185ce4672a79984e75382293683473b72a79a83473c822935818a24818a39818a6d801c16801c18801c147f1c8d7f1c8f7f1c8b7ec6517d473807e80472a7977c68f57b61287a93cb7993d77993d87a93c97a93ca7993d678974778974878974977015e7682bb7580f16e94866c2091748b05041c8003144c03145a731aab72a79b71e91c6f2ace7068727069186f264c6e945f6e94516d9c7a6c20906b004b),
      (15, 0x99949b15144a86af8c9994499e140c9e14899e14889e14229e14219d14ab86a91586a91686a91416464d9c64d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x79990acda6d4d49430d3a65cd3a660d3a665d3a0bbd22084cd9954c51abcd13a72ce2a526daf15ad2f53ad2f51ad2f52d0a9fdcd9955a31346cfa333cd9957a31347ce4a9acd9958a31345a5e7b1cd9956a31344cc3e2dcb05f3ca0bcec90675c88cbfc787fac6cf31c6cf5ac6b40cc52cf371e888b86ec2c4624c6c24dcad3598c306e7c286d5c04535bf454ec1c00ec04536c04534bf454d72a7dcbe4538be4537bdc635bce8671f2aa7bb46d4baf594b9d07d72a7dbb8685cb7540fb69311b51e81b4923bb312de6c1f1ab218d5b10184b00170a99346afa258ae997aa612e7ad2333ac1955ab01eaaa01bea993029112dda99301a812e3a812e2a612e2a712dca612e3a49a72a31301a5e7b3a49a71a31302a21a72a18139a000d29f84c5),
      (34, 0xde2cb49d14ae86a918de2cb0de2cb3de2cb57899f4c52c9dc52c9e86a917de2cb6c52ca1de2cb7c52ca2dcba01d71c4fdcb8357c6ac97c6afad95ddd7899ecddd6dad84f1cdcb834dbddfcda4889d94498d83297d52eacd71c81d6b6b5d6b6b6d6b6b7d5289d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x930db0999fdbe720d0e720d1999ff0a320cb6e9fd6e720cee720cfa320ca999fe16e9fc8999fd8e720e4e720e5999fe8a320e26e9fd06dab3de63f1fe542de6dab5ce542dd6dab8fe63f05e542f0e542ef6dab4c6dab796dab3ae63f33e542d86dab52e542d76dab86cd9965a316b5e4723acd9964a316b4e3ecf6e218d7a316eae164a8a3167de04237df9fe9a316e46dab716e9fc4930dcf)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2499
