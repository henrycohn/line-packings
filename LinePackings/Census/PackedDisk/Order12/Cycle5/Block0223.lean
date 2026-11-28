module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0223

private def images : List Nat := [
  0x118650a55bbd31008cc412517dd751008a3220f6d67601802742ad2ad330008a30a0f6d533008065224d2be34008064424b2b5f4122922018bbc4ef658809b93558cf1008ce512934c5b70104861a935c5f7038c2612778a57502846612934c5f70088c41a135d5f7030809b93558cf10080442a513bdb52014c40a55bbcf100142201cd9a4f100806822ab2b5f20088a71ad14cdb500804822af3b5730104692af14bdb512004b42af3b5731dd338d1e0229a77018430a17aad33a0184309d69ad311301633a092aeb200184309d59ad3175606201969a46b81aae01053b29a85b469bd60401a4f81af20088fa292c40a920188bbba2c83a4620196aa46b30212121457daac01046b3a6d5a63450acc30249abcb101046742ad5a67600886942e95b5f4201cc129078d2f2010d2859cb1a6ac89df49d9202316358db59d92023a27010d075aab1a66c58db74d66023a2720154659c34ce06010d07598b1a6746394220217aa4f310112341c55d6cc010ceb326b1a634010ce65a6b1a63448d779d620231e748d759da20231e788d33bd1e0229a7b8d31ac9e0229a705e44309948ad2f00d754ce20231e71228a010d3b39b03008e85a435b68833ab0008979292c1225001895b31ea55242201968a4ef9a471a5d84019cbaac69b4dc401a0d75a06201949a46b100d044a856beca3008e942835b6c800914229878ceee03284309d79ad319ac69addc401a0d91a140088fb292c9a471bd584019cb4ac73addc401a0d9a471add84019cb02c69acdc401a0d0090a712c79d5b0b100c5522919df21228a30213bb4af6ac697de4401a910118e1190bbca3401844b3a714adb5008c4a2ae98bdb25100ca5a2919df2bac696d60401a4f0008e342435b688a8db75cd2023a27a8d774ce20231e72500c55a2919df20404a231d33a6b650296231c34ce0670275340456a2ca58d33ad9a0341e5122ca010d3ab9b01225001897ab1ea20196552433be0865142201d69a4f134a8800891b316e65142201d79a4f10398430a17aad3353282201d79a4f148e765d5a0341e598e364d560339a50088e342495b6f403142201d59a4f10094c812c74d5f2a4aed43c478a880011d01190b6d276031422020faa4f32280ca5a2919df22018a30a0fbd53300886442555b5f7010d063aab1a676aac696de0401a4f1008a322517b6b66100e55a6919e340184483ab34adb7aa4735ddc401a0d008c442a938bdb71008834a0f6aeb60100c5522919df202c696d60401a4f0398430a51bad35000d02398b1a674008c4822b77b5730090471a778adb5100c4822b77b5731010471a778adb500886822b35b5f7,
  0x11d53404d922ca058c26126f8a57533ad0008959292ca3004bca271a56e3424800897a316eb3804a32671a57065942201d59a4f1b01d3231478d1023225010155bbcad70215231479d90240a12010d7a316e20152120d7aba2c40a4a010d7a39b07dcf1ac9a01216540ad0010d59316e2024a120d5b3a2c95c04ac1e71a56c40a54010d1b316e40ad2010d1a316e20292120cbbba2c40a8a010d3b39b020154120cdbc26e0115611913ab9b00114c11915bc1f2008cc229117d2f250916010d3ab9b0342ce10112ab4ab33a1200897a292c1221501893b31ea012961190b9b9b09a4f1a5d82011cb012cc1190bac1f29a46bb55c601191008ce231498d2f234a0e10114bb4ab1291201897aba2c800d2758834b28a05984309d59ad3171a1501053b29a874004b32a71a57250acc010c9ac1f250a96010c99b9b075480bc12d58cf3801d5348456a2ca0088e3410b6caf42014c11915bc1f22024a30994bc52f71ad0008959292c40a5001895b31ea0104a652c74c66ea3cf1bc9a0121651225020154bbced8bcf3bd1a012165100d02214d7d276bbcf1ac9a012165019d0008959292c03cf1ac9a01216512a4820195bc4ef1225020155bbceda3004b4a271a56e008ce512898ddb200996412477d57010112229878daae10212221477daac038c2612b19a5779a4f1add82011cbaa46b9ddc6011911490a30215bb4af83880bc92d58cf510154322056de6e81ad20088fa292c4cc6bb55c60119163804b52671a57075880ac12d58cf380a5701889ab1ea0088e41a4b6de3401a120088fa292c03004a4a271a56e03804a32671a5704cc6baddc6011919c469b55860114f0088c33a095d6f22018a309d7acd31000f17c9a0121650104a83ac74d5b20104a732c74ceb02018e40a8bbc4f365804752671a5704d46b9ddc6011917300485aa71a5729d4698dd860114f01046a32eb4c5f2000c26126f8a5752028a309cdbcd310104663acb4ce346380485aa71a5720246b9d5c60119103004752671a57020154309cdbcd3103880ac12d58cf32018e1190bbca342004663acb4ce3400004732671a5700006b4cdc60119112006942eb2b5f41200484aef3b5750104862a8f3c67612a88201cdbccf10114c40a55bbcf1100c82298f8ceb6]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x922704133e03930c0212510198df009250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x131ca1131c7c1231e6131cab131c89124e93119a001069810d39a00f6ef90d39a10d39a20e5f9f0d39a40cccc60b3a840a3d3e09375308014307052d06114a050407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x17f24506114b16f7b615dd63140551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x22334621145b2067d31fed011e67cb1d0ee51a30501c53331a304f1b6ecc1a36a219dc8d1804c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x23b38e1e67d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x2453b62453a11e67cf1e67ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x281c6a2ae756281c6829a97c281c6925c85427f35f26bd6325c856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x410bc844a469410bca405043432e7042458d410bc94050423fe3ec3e9c792d0c582d0c5a3ddcfd2d0c553ca934360c5e3a4fb7360c61360c5f3b07333a4fb81d0ee6360c6239b8e9380d5f37512137517537512b360c603503d82d0d5c2d0d5e34c02e2d0d3c0f5f202d0d462c5f900d11430f5f280d11462d0d572d0d010d1149330c4532d9e50f5f270611492d0d592d0d0b0d114b2c5f9431629030cd7e2fc9490b115e0cd1290b117d2d0d522e3c110cd9952d0d542d0cee0d11482c5f932b8451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x46aeea45d99b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x404ff7404ff645df1645d4b746a8a7405007410c1744a46a410c194ccf4e43313242458e410c184bcd314bce904bccba4a875a4a8ac749873a48059d405006360d4a3a4fcc360d4d360d4b3b07373a4fcd1d0ee8360d4e37512837517d29cb50360d4c4783ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x5761205670fe55d2c45453db53dade528f4c5153d65073892067bb1053e44d45ff4f4e834e46061053eb4d4601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x131af4626dd2373742566ddc566ddd3736d463e3f255e76a131af8566b20373756566b21566b224bb0e04bb1e152ad62131aeb626b1437371b616f6d616f353736983fe3ed2067c1131b3d131b3660aaf4131b3f131b3a5f6cc3131b34131b0a5eef443737105deccc4f312d131dbb131dad5c6917131dbd131db05c6403131da3131d9c5bf386131da5131d9f5a7209599d6a131d9a131d6e586ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x670c3c660716670c3a6886ca670c3d660715658c0864005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x6a122769130c6d80cb6c88ae6b00d96a12506918df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x85945885991284149c83a744825f20818d3c80d4cc7ff5c17e0a977d50577c03b47b02cf7b03d27a848d79813d78115e774a617646b87575bb74cae7061144733be772c6ae7103a970032d6f9dbb6f8d5c120d53121d996e0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x99df9f97b9a298d05798d05c6f9ca16f9da395df2795d9e59491499791496f8d016f8d57968c4595df2895d9e994914393917d8e91478e914a92494c8e91448a04529183b4120d548e9148900aeb8e914b8f59951231f6121d9a8e91468d845c8c80ae8b17a48a04517b033b89cdbf124e9c885129878002868031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0xbe9f94c0965dbf062ebea45bbe9f8fbd2e78a6d3fabcc60cbba469ba0bc8b9b50bb7a45ab88c12b7a45bb581f9b6818cb581f8b581fab581fba0809db44fb8a58ee6b30c5fb28733a6dabdac71c3abd4f3a58ebeafcffea459a0b14ff1b00c08afcfc5a6d9dca6daf9ae8d309d9085add1a49edbcdaadbcdac71c4abd4f41d0ed4a58ed4a85435aac3a2a9622da854f29edc049d9084a58ee0a58ee5a7aadba6dabea3304ba58ebda459a2a32a14a2d436a1826ba0805c8d84129f80ac8f51269edb489d90839c8f7f8d840c6f9b3d6f8c589b0ad99b16aa9a8022)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb7a45eb9b50cd78627b9b50db9b50fd68a83b7a460b9b510b7a45fd50d42bba46aba0c17b9b514b7a45cb9b513d4b423b9b516b9b512b7a45d1d0ed3b9b515b9b511b581fccb3f5ecb3f5fd33ba7a58ed0d2bc3ad2bc40d10dbed085c3ca5b78ca5bee9edc00cf70f5430fe6cdd2e3ce894b9d907d9edb443fe473cdd2e29d907c9eda5ccc4fc9cb3c2dcb41f9ca43c0c95e6dc95e6bc80d84b44fcda58ee8b30d4bb28737c4cb70c7655eabd340a58ec0c4cbeac4cb33a961fea58c3ac5dbf8a6d9daa6daf7c691399d907bc4aa45c5c3caadd1a0c4a93a9edbcbc2d619aadbceac71fcabd3411d0edaa58ed7a58ec7c35b58aac478aac3a3a961fd9edba6c2d61b9edc01c2d6179d907aa6d9929edb45c2d6159d9079c1d4df8d83fe9f80a7),
      (16, 0xe38862e386cbe2093ee18ef4e0a461df873adf86c2de073edd859ddc8961db86cad99014da0a79d9aee9d84dbab9b50e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa58c3ca6df24a6d9dba6daf8c6913b9d9080c35b5ca6df9dadd19feccae59edbcc9eddbeaadbcc1d0ed9a58ed9a58eccc35b59aac476aac3a19edba89edd689edc039ede499d907fa6d9939edb479edcd69d907e9eda5e8d84029f80a9d2b512d2b516eba45da58ed3d2aae9d2aaefeb9f97ea872c9edba9e9ebbc9edc05e9ee1b43313ccdd396e88eb39d908a9edb4963e476cdd3959d908952ccabe7679252ccc3cdd3b7a6dabfac7207abd3e2a58ec3a459a1a4599fa9622ba58c3da6df25a6d9dda6dafac6913c9d9088e450d0e450ccadd1a2e6480b9edbcee45619aadbcbe571fc32d3411d0ed7a58eda1d0ec7a4599eaac475aac3a0a9622a9edbaae456119edc06e4560b9d9087a6d9949edb4ae456079d90869eda5f8d84059f80aa),
      (36, 0x46a8a6e88e9dedcf4acdd3b6cb3f69cb3f6bebbba9a58ed2d2bc4bd2bc51d10e08ea87289edba7ca5c029edc02cf715a431082cdd37de88eb19d90829edb4663e478cdd37c9d90819eda5de76794cb3c47cb41feca43e0cf709263e47bc80d86a6dabca58ec2c35b5ba6d9a3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0223
