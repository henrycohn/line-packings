module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1883

private def images : List Nat := [
  0x12a1541013b38cc73215310179204a031d3310158204a63a69b00878d142742a9600879d942231d30595581848011d63284dac1121225751811a308e01193708cbada081008c44a877aad075a153100d9204a008d0259499b99483a573100da204a03a69600878d142008d271189ac2ca03a153100d9204aa44041315671912b4c04331d4509108b00415156719129b80413156819149c54c11017a20ce6455411017920ceb300433a145091264697500877c90244697609479b880a3004359d2509107d2ca99e2023123b4dcc310158204a73216310159204a33a504004dbd14464dd6310158204a6560e310179204a63a96500878c90292297609478b88064404151567191244ad4609478b88083a563100da204a756163100d9204aa3eca99e20231238becaa9e602312300984a99d3526f035480641c812ad3140805228e332d2012efaaa433b60863a5031017a204a01271ab2c34adc600af0a99c55a66c0320e310159204a03a64518566511035e40241c81299514ae0221503399404ae2328904399415ea02410e33152b40ce9aea023123341b24004fbd144610169a6267556351012bc682435e762664059d4508d071016aa66683563756f03100d9204a64536a00877c94274d36600878d142339709004dbd1049204aa3ee02322751012ac6e2435e7342c01364e2291461014b25c254a2700904640d4559d30114234d94441d792050ab6e033965342ae600899d942b308eaa6603416362664055d6508d09b08eba6a0341630094471a16626b2332ae8004bbc90433ab04004dbc94464e2a11017a20ce342e01364e2291455a2404d94408cea5e2a13d0c200d212a8033d0c2425701142331d444a1633aa015a0c2291212a803490c23a17955a815a0a200cea5dea1490c200d01228034a0a231d71008891a0aa5dae0114234692439960114234d94441d651012abee2441a7552e404592408ce51014b4582449e75522405992408ce0118242a8e3425634a80241c812997532c404dd4408d0552c404592408ce011824454e34a9752052bbe80341a530044656c853e3330808956e4545ed8b28a11017920ce030968a66aa3ce340044748ca65617a09003364a23a17a090024552339964b264055d6508d01180e9de04626ab60082355ca44a173004464ec853e913080884ec453ead11810ab644726eb4b236a00877c9424ba76600878d142599d09004dbd10469a124004fbd1449b2ce310158204ab2a8404592408ce1180eb2e04652691180e82e4465aa91180cb4dc4552291180c7560455a69b9a001364e229148aac404d94408ce8d2ca13d0c200d2a094033d0c24257,
  0x2028ab4582449e7b38806266612a91b45541100d920cebca0672ea201189a364682ee2011c9b4c041514e8190d64ea9700835de06b3229a00877c9429b2a9700835de0664c80726a2342eba3d02936e0341659b0041594e81914446d360947ab880a36eb81a434b880a2142646c6011d383a46a2ee0121a5aba0692ee0121a5009c6a919285d2aab8806266612ad18a14265e86011d38b08055e861224f64d54110177a0d044942652c6011d19214265e86011d16388055a86122517540435a0c509128380435a4c50914bcaab71a034b080a22d1609479b8807560692ee0121a564c041594e81914754806266612ad1b3a15310136a04a4454265e86011d36448055e861224fa31d6310138204a54502a3ec0349a5b82a9991cb19e2c7248064ec612a9170af3a00cb4c58480ad5700cb4cd84202965184c7c9100114293286442ef758043560c509122315604dd4408d00104a359cc922158380435e4c5091400956240c8a31d31200655e507119463880b266612a9100984748c855a15010c274d8a442d5038043560c5091210292430868594f74080626a612ad3038806266612a9114554600899d9c6726d3600878d142b81c49a6aa644e37300435a14509125c2eea8d2023267708c0a4eea23229808c0756ca232697d2d1500834cd869b004151568190f75669600878d94264d561100fa20d0b3804356125090d64c04151568190f5c2cea8d2023267abacc98d2022a27b3a69600878d14220191b2a833be4892aefa00834c586aaece98d202322782ecea8d202326775804356125090db31d3310158204a2028c909477de080104655a8d8224fb3a153100d9204a1224f50091bd1860114f9090dbd206659d3310158204a33aab8004dbc90463a15310179204a01a15711834ceca00910a11477cacc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x35be313501014772000f197035bde13500f1bf71b00f18c11376711378c1ab721191ade0d4ac00d4ac70c5aff0c5b020b90850adaf918638317d178020d1617d17a17d17917d12e020d1517d13017d12f15be0a035b15134a2616e67115c04400f1b2134a8e0ed7a912c83d12c83b035b17134a2c14772100f198035b13134a2b12f65300f18e11376a11378d10a71a0f12e90d48b70ed79e0d496d0d49750c59e20c59e70b8fe90adaeb09c6b5069139080a79078ea906913b048d02058921058928048d03035bba020d1401de8c00f186)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x3750e24ad28741906349daf63265164552e04024f448454d2493d6374c384568a347a4de47a4df464c2f45678444d54c434644425433418fb540224c3fa2173b29363e5aab2309bf3c9c6a3b1a163de75622a91122a9702309be3c9c683b1a1422a97c3750f33af60b3750e13af613394dbe37511138764937510a36764f35ea62348b8433cabf326515315bb5300d132fde8a2ef17b2d35982c4bcb2a8bc629d0ae2be38b2a8bc729d0af289c7a272e6f261268253c11252906251a0024969e230b031cb752230b0222aa46210c52210c5920a9331fdcfe1e0d501e0d521d0b111cb753)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 6, 3, 0, 3, 0, 4, 1] 10 222 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x4f2a434f4be64ece1d4d3d304c11f44c122c4b1360)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 6, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 6, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 6, 3, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 3, 0, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x61c60060d3ea64c6055de4dc5de4e363d3d562ce8461c5fd60d3e35f0f4d5ed2c35de4e45cdadd5be11f5ad3da59268058367557b44956cdc75517a354133053e12152935c511e55508406)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x6526916fe4026fe4016e45f56de2ea6cf0ea6b651e680adc67e0bb6526a56a64e06645e76953cc680ae767e0f16645e865269c6526a465269b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x838df9838df877bc0377bc0777a7a17139a182c727814d948097897acf457f75bb79d38d7ec6067ec6057ec7287d83637c4a607c4a6d7c4a6e7c4a627b5a867b5a827acf4678f6ee79d38f78bbe778bbec77caeb763a8476117d75c60175c600743e9873d3eb73d3ea73d5417083707203ac711146708404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x86999886997585191582c72b82d04084c5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x8b534a8ac5d689454688a75f88cac387d3b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x8f27b775c6f8904a098f4afc8e924b8e924c8dbbfb8dbbfa8cc00c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x93f0c47b5a9d93f0c5594a9992bffe9199bb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x6a64dd964a78957257585a91989a676a62ee964b8f97f08c654aa06a64de945351964b8e957258945352654a9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x9fe46e6a64f09e4cbc9e4cc29df04c9c53ce9becc2999d5c9a9691999d83999d7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 3, 0, 3, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x91a821)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xa953eaac4600a953ebac4601ab4f46a6ca60aa538fa2ba84a1da86a95541a8be98a73be7a6ca6da30370a73beca776eea6ca62a6ca6ea59146a44aeba30404a2917da1da82a083ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xae275fac53b0ae4ac3adc546)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xb01691af1d7faf1d83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xbc709cba4a9fbbd6a7ba26a4ba269cba269bb9f258b8cb8eb7d352b660f1b58ae7b4c5e8b3ecc263d3ceb1ccbcb2704cb1ccc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xba2691b1d687ce70afcda821cd99bbccf0afc74aa0cbe14fc726a5ca7523c74a99c956a7c83675c72680c63449c2708cc5cb8fc460bbc38adcc270c5a1da9dc15add6a64e4c052c3bf8f4dbe53dabd611f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x957254d565009570afd4f09cd3f523d2f09cd1f0af84c5de75c6fb75d00875d3bed045dfd045de9053c09053becff254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xac46fbac53bed6d008ac46f8d7cafcd6ca09)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1883
