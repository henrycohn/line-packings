module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2477

private def images : List Nat := [
  0x54e3661014408ce54e3561016408ce33ae8100938b15440817ac9e4544ed33ac4009156c24a1224e300978a99401148119948da6e1220e300979299440817951e4544ed30053b3888a299130817ab90454a0d0184baba0895da511813ab98455a299b2c2011513be88abad25c0cc200485caeeac0cd408046cae01228f3c5445090e200d46ca17b10119b142451e7b0092408ccaba0ba90119b142459e750094408cebc24d5090c200d2bc1d599011b3142451e7a0092408ccb3a0baa04dbc240229e7b090c200d25c1d5342e40090d7ca8a33ac8100938b1545c2adbc8ce2004833262011517da88951a0122cf3c54433aa4009176c24a6a04fbca8022a275bab2bc0cc2004803aa811a0b2b6f213aa4019934c6cabc96eac0cd408040114e309146ca17008d45110ebc24dbbab25c0cc2004865a62011513be88610119d942451e7bc2ad5c8ce2004803ab25c0cc200480090c200d25c1d503262011513be88122460114f8d2cc12206011577ca8cb3a6bac0cc200488d9e022a876c902a090c200d25c1d6ac2e01224d3bd44959e2451478b08050092408ccaba175090c200d2ac1d69090a200d0ab99650092408ccb3a159090a200d0b399490090408cab31d5b42ac9b8cb408041100f9214665a9111017821466524fa426cb38cb40804a3acb9c0cc200480090a200d09b9946cae0342ab1a5c4600903090a7d2573005561148b3e333081792284545ed50088119cc9d6f03081782244551ed3005361148a3ed1308158224453eed8b2d4510137184850088119cc9d6d00184b742a895da51180b9bac4652290184b9baa885da5118119b2c4551e91180b83ac46526911813732c45522950088119cc9dab0a99c8100968b15295da0342ab1a5c4940cb6dea023923300557118ab46694095030094b31d3838cbada60231237ca976a04a200d04b29671012508d0819c810093b3154a4520232c35cdc67101362ac2452276a04f952c022a27819c8100969b15464d2023ac35d60663920242c35d646a312023ac35ce06bc520232835cdc6b3262011513be884b2d371014508d061011b2a82449e78204dbca80229e78090e30094b29939901162ac2451e7700923090a8da8db101162a82449e7700903090ab524dba04d84a80229e76ca978204a200ce9b12023ac35d6067d1a034aeb1a6049204f6d2c022a279090e300968a9958cd20232c35d5c64ba76610158184a710099b2c255227ab262011513bec8819c8100959b156b99c8100938b15490904019d05d6cc8aa9661012408ce8aad361014408ce610119aac2451e77d2cd9204a200d071a04009176ca8a8204d952c0229e7,
  0x9900e3091462a161466c300967215401150408d69b1d501150408d4b31d301150408d49b1d61220a200d69b99401150408d2a31d65523661012408ceb30898d26033963b40cb6d6602392300916819d451193100979190ca2a2fa49a0122cf3c54400917819d451193a38cb9da2023123a38cb9de20231236100983ac25526712a4e200d56a216a204f6cac022a275101165a82449e7bc9a01228f3c544011969285471910710099b2a685d631009771a0aa224d510119b2c2451e7651479d9c20120973276510158184865a345101371848a204d84ac0229e79204d85a80229e7b322022a877c902b49e2451478b080011d46285681912ac2e033a6b1a584a59e022a476c1021009571a0a921b7bc2a01224d3bd44942e01228d3bd4433aa8100978b152300925090eb41b500915819d251196b51a244a055b8c01298e200d49221671a08100959b156a4d66859c34b08012a4c200d5821d6819c4009176ca8a4094401a146caee01a12409567119412a4c200d6821d455a3361014408ceb51e022a476c1022005371988a2ad1200567198892a91200d04094ea3257011979285471910300925090cb3a1510096619ca922155091030092a31d644aaeb40cd5080484aeaa204d718044080e34244552ed65a92510117184875a62011893c68a342ea100934b9947c8cb6dea024123710099daa683563546f361014408ce5100fa4ae2441a7546f461012408ce5100f8d2e2449a7646765101571848510119d2e2435e78204dada40229e765a2022a877c902a5de022a476c10295de2451478b08095566859c34b08044ae012a8f3c58401188119d69aeb0a356695a034b880652e2011513be485081795224624ef1220e300969299464e2022ac77d102b45e022a876c902]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1a66970e3c861cc60f1a66961b288c1a66b01a66b11814ff0017b40833d20017b311950611950711950905257d05258a05259e05259704263b04263e0426440426410429a40429d40429d904263a04263d04264304264019a5d60429d30429d80522bb0522dc04240604242004240504241f042fd502b00d1814e80017aa17b00d0db9ef0db9f017b00e16a64716aa020db9ee1539ef14a5ad13300d1215081195080525ad042647042a02042646042a0110deac10de680be7d90be75e0f61710e3fc80db32a0db32e0db3300ccfec0cd0710be7d80ae4bf092ab5039a5e0833d90833d501aee6001a240720fb0620160522d00522cf0424130424110424120424100522a30522a20423fd0423fb0423fc039a6402b01302b01401aee7001a21),
      (79, 0x1fd2720db80a1ee0b329e62b0db80c0be6d22b58920db80d2ad89110d4530be7902ad8900db3280db32c0db32f0cc6d90be78f1b288e29e62d17a9d428e6c127c8eb17a9d527c8ea0833d7202f6d0720fa06201a0522bc26a2e10522dd04240804243c04242204240704243b0424210522ce04240f04240e0522a10423fa0423f9042fd717aa0202b00e02afd617aa0302afd702b011202f762566b92566bc242f6f23c6271fd4251ee0ba1dd1f51a66da1a66b61a66b71a66db1a66c01a66c10833d403a6b103a6b922c35c22c35819a5d4213b83202f6c1fd40a1ee0b81a66aa1a66ab03a9eb0e3c8d1dd1f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x10d7cf0be7e43d55c53c2dfb3c2dfd3c2e1b3bb7bc3bb7bd3a1bc90833db01af0d39a0562c20960522d104241504241426a2e004242a0424290522a40423fe3815cb02b01201af162da0122c209435a8b235a8b435a8b335a8bb35a8bd35a8bc37a84037a84136139135a8fe35a8fd34a0102c2088330e432f8e8e2e88a5328d9a310d933085c92f8e9c2e88f526a2710424280424272da0262c2095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x49b07d49b07e49b0804d177f49adde4b9406482c80482c83480e57470a5d49b0c249b0c349b0c9482c70482c73480e48448a5e448a5d448a6e4d1a074c2e574b93f946acec448950468eb2470a614aa97549b06649b077482cec480eb247095046ac7046ac73468e48448a63448a60448a62448a614506eb448a7043a19d43a19e43a19f43a19c43a13a43a13b43a13c43a13943a12c43a12d43a12e43a12b420c56420c5741078140a10240a1013f21023f21013e0058)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0x6ac4266ac4276ac42c6930c36930c967ae5967ae5567ae5667ae5867ae5f68a8be68a8bf67ae576613f96532fc653330092abd5d2b1864a98b5d2b055d2b0e5ac2bc5ac2be5ac2bd5ac2bf5ac2c05ac2895ac28b5ac28a5ac28c5ac28d633c0a6242206242216242236117a25619ff60c07355a69b5ac2875ac2885f927b5e3b025e3b145e3b195d2b355d2b2d5c8f2b5b094d572bc6572bcd572bcb572bc95ac2695ac26a5ac26b54426a5ac25d5ac25e5ac25f54425e5909fd590a0b590a0f588a0a588a0b588a0f572c4c572c4b572c4f572c4e572c4d54428a54428954428d54428c54428b56269b5599ff5442885442870e40735302745202ae51025b508c574f87814e213a4e21394e213c4e213b4e212c4e212b4e212e4e212d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x6e44346e44366e44386532f965332d1b28ba69307e6930806e44226e44276e442c693066693077692df96cb32c6cb32e692dfd6baabe68a8bd6cb32b6cb32d6da8ba692dde661406692e116cb32f6cb330692e1b6baabd68a8bc6532fa65332e092abe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x49adfc49adfd7228bd470a5e4c2e364c2e567228be470a6049ae1a49ae1b7228bc470a6e712b24712b26712b2576bc0a70c22170c22075127b6fbb146fbb02740f6e740f2b73894d4c2e374c2e587228bf470a62712b2270c2236fbb19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7e344f7d296f5619f07e344e5f94af7aa1ed7aa1f07aa1eb789eea829ee8632ee923c63e1fd41d9353b79353b66328a65619f68dbbe55f94a97aa1277aa1297aa125789e788c11fa90217690211490212492215a92215d9221e18f92358f92369191fc9021f27aa1f58f9299789eee8c1219632f868eb3438eb38d8eb3448eb38e6328f45619f58da6505f94ac7aa1797aa17b7aa177789e958c11c28b29108a126689bc0f8853d58853d67d297284190787e4cf7b94237aa1717aa1747aa16e868dd9789e94829e91812ac78012b9813c2185611f8561207d296b8419088362f97b94207aa1207aa1237aa11d789e77829e74812ac68012b87f34457e34497e344d7d296e7c185577189a7b94247aa1ee7aa1f1771bba798608789eeb771bee),
      (32, 0x7d2fc223c5d61fd3b09664bb9567d07d29735619f794e0fa5f94ad7aa1707aa1737aa16d789e93829e907d2fb323c5d71fd3b19664bc9567cf7d296c5619f894e1195f94aa7aa11f7aa1227aa11c789e76829e737d2fb47f343f7f34467e344a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1dd1e8ba976db5d3f2c5f36bbbbe7fc45348ba976fc33b78c33b7ac33b79c2a52eba976e1cc55a9ec61ec1bafbc0c60d23c614be29889ec611bf68eabe29891b28e5bda989bda90eaa3e92bc736cbbbe92a845bdba9791ba97a7b91794b91796b91795b81461b81460b81462b73c13b6bc16b6bc13b73c15b6bc12b5d2a3a95347a5529fa95346a3484eb44851b44850b4484fb4484ea3484da21258b3127ab312799ec55fa95348b2252eb193f3b0976fb0976ea445c1a34df882c5c1af12739ec563aed349adbbc59bd2a5ac7632a5538cab538ca34deeaa3e7ea951eba951eda845bba34df778c61fa7a950a668e2a553f1a445b7a34df582c61da21462a197a7a094909f46209ec6159dc5c09c126f9bd3f49ae84c9928659828659794b4),
      (57, 0xd38834d38836d38837d286bfd286c0d38a13d38a15d38a16d286fad006ead187ccd187ced187cfd00780cf872bcf869fcf86a0cf8755b5d29f1dd347a552a3c45342ce47c8b5d2a1cd7874a552a1c45347a34850ccd2a0ccd2a1ccd2a2ccd29fa3484fc0c55823c5bccbbafa9ec55cca736bc8bb7a1b28e6c9be7fc8bb79aa3e7fbc736ba553f2a845bca34dfa78c61ea7a8e6c7c55cc7c55dc6c558c6c559c6c55a1dd1ed1dd1ebbbbe7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 4, 0, 7, 6, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xd48636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xd50746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2477
