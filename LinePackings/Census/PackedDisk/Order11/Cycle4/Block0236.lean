module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0236

private def images : List Nat := [
  0x332881008f54a0244080339759b04e990066263450a91200cc4be4a122460114fa458285480339734b184026ae81a4b1b0d051002921f4019ca2005043642440c022ab27b0cc988045468f40191119d59aca8100d38208c53ea2201f4428cc9c5d56891091d440540472046532338008e408ca64ea0011c81194c8cc4034dc823150a88807c90a332918998a2004e44a8694002451af510c0155cc221519c0ce9204061154600937184a442ac3394400a089514243080341d3a468f011523b5026d5e2442475100683802449b45114024102331d3ac00472046532938090a200ce65253011c81194ca460245184038cb9808aa38c2821b38900fa4942434ef1228c202065ce2403eb25090d38a6b019d44c58414aa60114f8a5801224c201c65c45099804555e961a931008a8bda815264019898bd409ac46754ad82048830c02494fa008aa30c2821d31424e200d46ad228498401a8e5a612a9002435e751994408048a9f212a4e30094626227518401a6b4c44ea288034d898821271848a34ab04e88119d1595af012b24098682e640468c5090f38a923008c7c52ba10119314243cee20133a304a89e40255e8130d059a50200486d1ea50914710103366e012b3819424354245184040ce9c804ac102619cb955e022a076a04a012af4098684ccc7204024d51a2804ac102619d38d5e022a476a04ea3448848ea20004549861410ea564d121d03a8806d1e24424751002721860120a9500c238c242a15980958aa4f69c699d05161808229eba8a6e301046457404dc6111106ce805b8c22220d04c5159808231f198a8c3010453c13145860208a7d2408b0c2221cb1200d940c475573624047546b8184a43880341b59ce29011951adc648e705d5cc200c40323454dc919c0625102532717a202ab4c0511d381a440090da3d425218401a0eace279a9f462480119cc408048aa9248e2eacd8a200d285080121af3a80414e8e3220d580c49204a6522f9a620232877a842429c60128c8cd10155c60288c99a006d10222a6f9c52023aa35b4c020a346190e9acd00364811154780449b8cc5522948e8e9c58a200cea8a6b30104644809bd948ad233901453251724672028f54a2c48cf1a026c3088872e75145860208a7d2628b0c04114fa445261808229ee81a481018455194328801391093aa29b0c041151740d45080c2266ea9a08101845484803e8a21993889007c94433291,
  0x24428c201c65cc4884944038cca008aabd0261a13011558204c33a624398401a6b8d0cca2880139109090e510069b23433a8a200504364675208101845480464102351cb9808a72046a32330114e408d26469433144009c8848c014eac2214f8c0cea28406113330053a308853e299c404650ef50aa6741020308a900c25ce8e441a5300519b088551e600a346110a93c4603648811d5580c25d5d0449a5600938184a43ea201ab24118a8be149100673563489d5200cc4ce2a009137180a23222012747194c8a660256061290f682123090ea34ab1290e300946466201a88511cc9c440356082315278804ac10663a6b100d1a288e64d20129f2321948968243080341cb980ce82040611521cd2c8d1cb3008663942012698d0403564a23989899d050804ab1331220e200d56ae748a40474c6b699d348090a8d6d3008c9204aa44ef1220c200d572e738a404650ef5080684942455a57a0d0928407119403a8811a13595aa1218401a0eace4024102331d558254309107b4ab980957184a441a693402451f15128024dc6129106828f119938aca89090a200ce6522665142012698be334808ca8d6e34048ab4c0511d3700958184a449a6651020126a8bd934808ea8d7030e917266c51006809157180a232719a4047546b69850a900672d3360952618047a63433262011517d102550c0232299b815988d06acaf44cce51002821b4a10099b1c682c6665142012297ca914808c98d6e319911008a7d248]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x20b4648b5605482d1440c21e42328e89194748164396324b9724b1a21098cd88ca2aa4442f222217a0c92e704ed35042603713b4d509da6a482d1942d583220b451810877416504e3f362e1138b20c1992878b3843b7e3c15ace10b56bd456b23e0c28ea1c15f68d8d6d816503c3537541925cf0a1c6dc50e50e2e81961740d10ad600064973a227163182f86889c7ac5d03322b59be16af810ad6464084fe20b283112141e0a1c6d8425f5c24284413b4d3884b35048508a22716510966a87861743c2ff41d17150e8b8f824404c1222ee0910340d0b7b8605ea02c1a30160d940a058b04c2f142216020f0a5b011833830886c045f680b202e0117da81086c80460d00c2bfe0614780242f50165044090bd701179c008be900ca9d8022fbc02139d808bbb4005dd4002eec),
      (5, 0x4f4bf226b6021099a6094d192466c01)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 4, 0, 3, 3, 1, 1, 0] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x1942658c41dc00c28ee2c0d6018434e8be15fe5d1b422e8db81606af4b434bc5d1b372e8da69746bb02816365a1a902c0d7c9606be0b0357e581abe0a058e0502c7cae01fa130bc82a858384c2d80a60080500a5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 5, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 5, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 4, 0, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 6, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xda3e726d1f38368f981b47cbcce3f386a0ad1348f991a47c8cce3f62671fa8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x1d4b8d4dc52a26e29503710f61b887acce467272336738952b1b882ccdc417a6e20bc3710381b881bcce460a672306)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 3, 3, 1, 1, 0] 4 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0xec3ff06e20e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 6, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x3d1c3e9e960e4f470ea7a583c3d1c3d1e8e1fce466d27a3f454d9b539f9a4d4fc92787a5f6e3d1f901e97df4f47e747a58203d2c11260ab4cfcd2087a5e3f4bac58a509711282d82920d304698ba2409e4cf255de8d31f54793b7a34cb951a65c48b14ab4492e321c4bc8f47130832e6942b2f81e8e235065cd08565f13d1c4aa0cb9a9026e26792b3d3f24ae1f16fd4f47f22792b3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 0, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x1f9a4b970190e7c5c073f24a22d09a5d684d32b426955a1349acc368d684d62b70da75a1359ad09a7d684d3ab30da65309052c06a0d603340af0d3856011a2ac286d5049868d3282469941a34c9fd16295e8d328146993f22c52c14c1414a51a44448b6221c4bd0f4b0807a38833d2fcd1e8fd85461378a30f8f3d2c1f1e97e59401472a00ad44f24d21e8e2193888e07a3f73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x752e363a97219d4b914e254b0ba25653894f99c4a910e25402752e4f3895369c4a82cea5ca4712a97)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 3, 3, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 0, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 6, 4, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 4, 0, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (70, 0x19c52eacd29c4639a58b0c699d7c1580cd2094669105b5c7e059a4758d53703618d3b2f82b797c16febe0b8b699a1bb38a83d8e68d4cd22226811d99b8a5319052c6c829646690581b8879d9043f8c821fd639195b1c8c958e4654c821f463919831c8cb19a5856c33a063919a9338aaa58e6956cd2c0f639a563286a30dc41626e20b9641062b20830990418c6e206b64104032082058e45ecc722f063917ab2081e18e45f6c722f762935d31499018634febe0ae15f05c0b042c49821622c10b3760858ab042cf182171ac10b925f05432f429717a14bebd0a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xe60ab9720b3ab8c7cd5c63e6ce31f34718f99b8c7cb1c63e5ae31f2b718f9531c7e5d8e3f32df0bdb6f85f2b842dadbe17badd00426d052e368297db02b2ed81596)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x11261f18921583f895e6223ed50e406378a0b2bc505b21a7cf90d39dc78a60c42d2b4212589af141694c1a8d419c751e282c4f14171518495c1151312e6f390359a67780dabbc078a0051fcfe28197e2cbbbc4c609e2631afa122c7c05bc2c06a3d60334af712497898cab40d5d9461612982aca4b9cab3d0fa1de4f9baf1318877814b3b42e11d458f6e92369)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x681efb340e6699a53a8cd29bf669048b3488219a53b70454498db8ef334887a06b34b0359a481acd1d19a3128ad1874568c24babecd0de9f9a04976cd2c284c1561ce21ab19a580b4065bf9f2cd2cf2056676df649758a99c4353340f7d59a587b1e42b28f21a1cdcf3423c642b372dfe9a0d924cc6cc59a73eccd39e9669cfdcc0d5ea523e892e2d0f9716874b494be54552b291f3c930595c9153e64292cd1e43468db6c733488659a442ed023b28c0c6248d981246ca9123660390a4b248d950e3c8689236600669055b3482a62ad3df1569d98ab4f748525ae2ad3b11e43458ab4f6b4091f5a048f71c31398b9fe3c5d0f4a370bdccd2bfb6695fbb40e866306d609b369e4d9b4fc560b062b05a51582d18ac1604560b422e7f831582bf8ba1e74560b3da07842d03c1f),
      (39, 0x47933199a5386cd39ec669049b34882a9e31eecd23aba62a84485259636e052cd22216811d8c8d6aba4292c7235aac669057d2976ce4292d51568dda1bd3ec85259e86f4f8d0247c68125e3408ef8e466a9173fc68dc368334b039a074309b36a6a52f0952976d62e7f813c8166a4423845cff0a710e74d03c20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x5b0426eb2b549565962b53f11d88f65ec47b49623da5b11ed9d88f606c47b31623d83b11eccd88f6d6c47b69623d82b40b3f2c06a11603343301850b381c7d805ab6ca243b2d251ab11744588ba26c45d212d253eb11749588ba465a4a6ca51a48980c38d805ae6beb0e3214968a1bd3db4092e2b8c7c9173fc49c43aeb40f7ad461338a30ef6ad0789d683c62b2b3b35659818ab4f648525b22ad3af1569ebacacedd59660a2b059d173fc38ac15f551f3865c74652e3a28a91d0a54008316033315003ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x19c5426cd221b6811da60cbf4d9c5421235ec9669056e147dd3065faace2a128ab49134091faf4473ece2ab26695ff45ce83268353abe0ac24d9b4adfcbda2dc5cb31737f9c02af25f20622fe5ec6ce2aadbe40c3340f08af47247752866b7172adcdc732e03b23781a8abb943f338a8522ad243752868671559dcdc5eae03b1f701d8e60858a5b8b9699c542ace2ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 4, 0, 3, 3, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 6, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1900a9cc98fb0e505adf282d21931f71c7903763c87ab1847298b1a3bc805a0ae09d9f1e529f8c391cc58d31624292312169f870b88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 6, 4, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 4, 0, 3, 3, 1, 1, 0] 8 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x19a0968cd04bb66836a3384bf19c1705cd0681e6836172e1cf3970e38cd04d8e683ca3322601970fa5cd04c6e683aaf2e1cd1970f66cd076d6683d673225eb970f54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 3, 1, 1, 0] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 3, 1, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0236
