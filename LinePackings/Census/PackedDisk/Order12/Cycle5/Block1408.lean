module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1408

private def images : List Nat := [
  0x184c229117de55118104488d7d15650082a218f3c6d3008c4629d14ced551016120cf6d613000825218f3c693100c8849cd2aeb601046531117de5500004120cd5cdd101882721955ced1301c2229914ced500886439536d6170104c551113be560104a730d34d6172014c11915bbe510104a650d14cdd60114261a934c6ef3008e121576c6933004e231534c697011825228f3c6f3008c4429d56ced110088339935c69700082321935c68f01142719954ced11298041a8f2c6f301844731135d6172018a120cfbd613019c4129116de552014261a934c6ef201825228f3c6f3008c462a8f4c6f30104a331d14ced5000001190b2b60f01046651497de501200454a076d6ce011424424d3bef430044651c95ced0100c4441cd5ced4500824424d3bef401882441cd5ced42300ab51c71a670010c25498f4c696008867590b6d6122018e3404bbc91401142339934c6976100eb4d433c688008c45490f6d61600904650d15cdd6000823398b4c692000035b526011d100000229871a62e00000120cd2add13004e8590b2b654000824414d3be54008c45498f4c69620142339934c697200cc1290fbd6133008e1214dbc693100883398b9c6d422a80b324919df02004a331c99d6d0200cc129117de5501186742cb1a67461016550477c9100118254a8f3a6362004c33a095d6d211810449457de8c30808849c55d6cc1180e855056de4a0184e658898d1521100e531078de92100c442a517b6f56100e558478d1120114c11915bbe51bada3aa5e401a51100864494d7c6960118a120cfbd61362856010c9abe5100906512938beed30082849cd5a6b6100865218f8ced50284c010c9abe5102da3aa5e401a51000c4129117b655100c4849cd5a6b6100865518f8a67600906231538be970100e530478d1120100c550477c9103004483a495b6f43004475a095b6b2008c82298f8ced5a1140b324919df0100c4822cf6aeb330082742cd5a674100865228d7c6f301140a324919df00008271a8d5a6710114063a8919e3201810121457ce8c100c4742cd5a6741008654a8d7a63661140b3a8919e32100864424b6bef40004433a095b6b202894120cdbcdd10308e3404bbc91460086b3a8b1a63260086742cb1a6747100c854c35de486101674cc35d60802ac4119156be5170086b418b1a67415248010d1badcd100ca44a0f2b6b6800867498b1a6b60100c74cc35d608000867418b1a6740308e1190bbc69330810755854ceca0184e231498de9202052229878d6ce1100a44a076d6ce100885424d3bef40008663a8b1a63270086642cb1a67422ac063a8919e3200946239934c697,
  0x2284064a8f3a636120045425569df733840642cb2a6740104662a977a6331208082acf3b6b3010c2532514bef51224081a8b2b6ef30082821cd5d6d3100864414d7de54100c4531117de550090081a4b2b6af0094041a4d2beb1000c41290f6d613000861214d7c69330044732095d6d2100c442a0f6d6d39090081a8b2b6ef0008261a4b4c6af00044331c95ce90008ca231d14ced5019c2229914ced501182321d55ced1500829228d3bef1b469372ccd40804000825224d3beb101046639498de9201048549878de8e1008a440cd9d9d40008a120cdacdd150acc010c9abe5100804531077d6500004a010c99b60f01046532497d6d01200492a076d6ce01802821c55ce8c0008c1190babe5100046231497d6509da9172ccd408040080442a076ce8e0025172ccd40804008868390b6de5420154120cdbcdd112ac80188dacdd100906231517de5501186121577c69371010655433cec801844732095d6d20008a120cf6d6130100e64d433c68810088848cd5d5d60118e1190bbc69301882821cd5d6d30104e659493c69220182321d55ced1509880188fbd6130104c758c95d61220186121577c6931214091a8d2bef1008c4531117de55018827228d5cef110106231517de552018e1190bbc693300901214d7ced5100ca231d14ced5008c442a0f6d6d300904331d15ced50100a651c71a670000c22298f4c69300082321cd5ce91040c0712491aead30044731135d6170184c2290fbd6130100a120cdacdd10288c11915bbe51118085488f8d196]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x9b9a10727a1080df8073c07080df9073c0306991505197505199802460602472804f5bb030363024605014f4500538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x99146074aeb0d3bec0d3be711ca6212da8211ca6e11ca6012da8611ca6d0f460110be980f46000e917d0eba840c53eb0c55410d76ee0a04040c53ea014f4600538f0b83ac0a0370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x16178915cd941347271445e313504013472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2316f616182c3c3d4c3c3c1a25a70625bbe93b8de83a0de423182c396fa5191d9a1931f63859952496c4191d99249458376ccf191d6e12ecd1193130369d6e12eccf291af72ae954191d6c292d6b34d129357386331d9c34ccc61931e6331c7c191da319324c32f386191d9c313d4c307209191da5191d9f2fdadb1932521932461f011b2e846e1d033e2d05512c04042b0d512ad3e1191da4191d9e290f571d02e11d033b2804512703a62703ac1d02cf2703a9269d6a26b0ec2316f2193d3f26bd3e0716e10716e324a0d8248e1c25968724a091248de523182b069afa191dbb2227ec216917191dad20a7a9216403191dbd191db020caf21932c31932ad1f011c1e049a1d03361c840717832d1b0ac51ac5f2191dbc191daf188912178235),
      (2, 0x193d2a3dd990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x4417734417a54417894745e34417a44417884049c9013e9846c60145127745149c4417724417a34392654392754269044163eb3fc6bd4049ee404a6e3fc6ae3ea7ef3e999b3e9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x4bbc004a805e4985cf480ac3481685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4c7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4ef88b4df889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x5845c257ce1356c5c255924f54cdc2531689524dc251124d5098de480ad64816a74f005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x5c8ad65c88ae5c8ac35b924d3b8de64f00d95a05cf5996895996a75308ae4a80d9073c00599685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x5e124f5d18de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6185bd609685608ac35ff889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x7645f2719daf719dbc73198d75c5f57491ff73199972c028718d5d70998c7099986f198c6ec6056d45f56c998d6b11ff6a1200690552684028650d5d67f243651daf66c5f2651dbc644605631998629999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x84926883061b8200907dcbe7818d3e4bbc017dcb3080d38e7f0a8f7e8df94bbc037dcb4e7c89120d538d7b4f457a82357a83ad790de5781687718d50780ac5770001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x8f45eb719c85719ca88e12098db9a36f19638ce9808be9156c99898a134b8993078883c787836186036b85840663196c629997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x9753e1719d9e719da49664ef75c5f68e12399546bd946293718d5893e4ee92c72b6f196f8cd3ea8be4026c998f8a18e189923887855991c02e650d5e67f245651db0906403651dbd64460663197562999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x974b4c6532ad6532c357cdc357cd93654f2fa2999ea117a354cdc7524d78a05fe6368d08524d879f75bd9ec727524db7524dc491c0259d5d629ccaf26447289b03369a03ca903be999199d98914a858407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x6510e3a10b77b127ecb11996a11772b0996da05fe5368cedaf75c6ae011c989147ade104ac049a719d99718d53650d5c651dbbab8030aa1255a91af0a80400a78142a600cfa5f58aa40131a3803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xb49265134a70b49275134a7f099144074ae7b7bbe711ca61b6c6b8b546ae0e915e89f5bb7a832d0b83a9b492ad07279d080df7073c05b4925605196cb3f58fb280d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xc499156f190e46c6008992024392566ca7ef6ccb136ca7ab404a6d3ea7ed3e99973dd98f16182bbca7a93c3c023b8de4ba9afabb494c249358c36954369d6c9f130bc2c949c16917331dadc0813bbf849cbe03632804522703a7bd8370bc96f10716e2bb207ebb0da2ba9af9b901311c8406b880d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xcaf5d1c998dfc80dfac79250c618dfc51250)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1408
