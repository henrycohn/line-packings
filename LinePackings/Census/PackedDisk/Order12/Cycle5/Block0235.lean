module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0235

private def images : List Nat := [
  0x105462aef3c5330104674d898da8a001d348d91510060104885d477ca8c0025148d8f51006ad9d348d91510069de9148d8f51006100867518b4c6f29d2d148d8f5100620046651c95ced030810449c55d6cc3080e442c55ce8c1180e656055de4800900338938b28a008c44494f8d2cc008c44414d7caf430044549898d2ce1180cb4dc55d608100c45490dac2ce756d348d9151006008c4551914ceceaddd348d915100600904651513bef201182448d55c2ce055d348d9151006b55d348d915100651016a45834cdc60100c54dc34d6060100aa45834cdc63080e855854ceca1180eb55056c24a1100a955076c2ce008c45498f4c6f49d6d148d8f51006a4ed148d8f5100604e9148d8f5100601844651497cad03080c74ec54c68a1100854a076d6ce1201033a456de8a0104c33a898de4a0088664dcbada080104a442477de8c008c46454fbd24800082440cb9ba8c00002339056c24a22816646833be4801142440d59bacc12240338958b2ca0100c74d433c68851016646833be4801182341177ca8a008c464d517da8803ab348d91510060100a646833be48abaf348d9151006b3ab348d915100620142440d59baccb527148d8f5100601142339156c2f2008c45510f6cad000082448cd5c28e0527148d8f510069dab148d8f51006bd27148d8f51006000823390b6c2b200886651c95ced00027148d8f510060001148d8f510060114e30a2dbd66933ae400992a2a29121c401a51b2a8d1220401953b328f0114e30a2dada6933ac400992a2a2950092409f0adda75090c2022eada6754ec02305571a08a0092409f05dda703091b52671a56e7009030ab2bb5696ac70bd6440190faac72bb60f418048009230af47b569151e03494981196532602385781a88b2c72ab60f4180402a86122056cace33aa201111b2a4da008811a575b5f103a0a232c33ce88332a20120fb224baa470badcd91804b101162a7479c69b900fa2a3269c69b901162a7479c6955a202305571a48b100fa2a3269c6903aca232833c648b52224340b919c430056612af8cd2b6008e30a70bd56902897a46433bda85090401ad59b22fb19c400992a2a2991a08101aab51e53228012a13611d7619c400a74b2a29532c02385581a4833ac201111a2a4d41a4a101ecb522585ea69340f4094471a0400994b2a69332c20120fa224b81813b3aa91acad12a86012099baed9181583ae91acadb08158226f3b4ab9008811af55c1afb008e30a706d56961a0400ab67aa6971a44009968aaa955a802305371a08552e02305371a0880817922af3b4ab7009030ab26dd69a4ae24340b819c4a2ac02305371a08,
  0x12140230d3abaf001282448cd5c2ce201ccb4d433c68820194b45433be4812980238c9ac2f212a80230c99baf002a82448c56c2ce341c023053b2a88940c2011167d1ab33a0012097a2a6c122c0338938b28a341c201114bc9ab33a8201112bc1ab201ca64ec33c6886594e20270aa46712200338959b2ca2018ab46833be48342401208fb2aac32280128919b2eea381681a6d2ac6933a8201111bc9ab142c0338899b28a9181683aa91acad00a44551874c6ceb314e20270aa46701a04755834cecab514c2022e9a46712204019559d9ed48eabbc1a0349e5a9d33b3220129e5009ca232893c6f20384c22ad13cd3533a0400994bcd2b12904019959da2fb01c464d433c6880488811a155ddaf0504a232d34c4ef1214601213addaf8381691aad2ac69a8e69bb960341a513a0601194bcd2b70204655433cec803886122176d57314106011d69d56d32202011559d9ed91ac01208f8aaac90a803408b4bacc01a401208f8aaac00a403408b4ba8c01900128919b2ae41a80128919b2ee1481442af13bcad019c2011138d1ab0314e20270aa467038c4009948cd2b001c464d433c6880514c2022e9a4670094e232c74ceb020150732a71a6f2008cc23acb4ce342014e65a671a6b00104e342cd5d533011c811a8b6de33010ca1228d7de330184e232d14cd757560c2012ab4ce31298601249addf1011461220f6deb301286121cd5de7181812b3aa91acad12286011d19dd6d011c23410b6caf4acae24340b819c47020a232c33ce88952e24340b819c404aa24340b819c4001ca232833c6480089033ac95d5b281ac2011499d1ed13014522ef2c4f301a02011499d1ed0381481a6d2ac691281444aed2bcf10188812a517ddb540a46011d1bd56d20146121cdada7112014942eb2b4ef201461220f6deb30104c552cf3c533342440098fbd52b12a84019cdbcd310114811a13addaf100c45598f8cd35008c822a517ddb512246011d1bd56d00906011d19d56d000861220f6d573122440198bada2f0118811a555ddf112904019cdada71010ca122556ddf175a0c2012aa4ce3008ca232934c5f70288811a556ddf1800c47598b1a674142460118fbd52b50ac6012134d5af801c23490b2b6f4bc2a69340f409440389030ab26dd6900946012134d5af001461220f2b6b30284c23ad54ccf10088833a135d5b70181283aa91acad201861220fbd5732014811a13addaf2018811a555ddf100812522ad2bcf10008811a135d5af00812442ab2b4ef0105461af35c52f10150322ef2b6b30088e332d14cd750004c22a8f3c53300044019cd5cd310014c2022e9a46701054532f34c4ef,
  0x12280228d19b2ee]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0xe1f8688b007c45804422c02011601088665e44332f021997b10ccbd01ecb4c41803c1fb58e0f4cc8074ec38387e1c1b9b0c0d0b7c004eba8014bd2192009011eff8525fcc3041d805c8c6011efd04f6460047bfa0fac3307de5d05e80902c840c10d658011f0204359641f797016420202d290004ebac0275d800a5ec070cda057c934292fda04c89809ec730498b0c22e5f40fac3107de5c8331f6021acb40fbcb7025275804ebb41c33640bd0ea03ceeb03721c017a1da0dc86f05e87581ae48c0d81900cc78805e87601b031c0949d0013aee01194b008ca4404652802329705e62382f31241798900bcc460509720284b941425cc0a12e704d04e820838c0f65d606c3fd02d265812930009497e031ac1009d78804ebcc046544013af2009d78004ebbc014bd600a5ea),
      (82, 0x3f6b102f3d280e1f8803eafa0611bf81fb58d0e1f8783eaf985e61c61fb5b10e1f88870fc481f57d4241a841736cc8525ed43fa2082ae05813b1658b9b6681f57d80fbc900663ea0b9b6601f791e1fb5d00e1f8a8906a045be1b4079dce0fe8810ab81304ec5942df0db035c8801b02d4198f042df0dc03605a07ed734387e2c2c449616224a8b1125c5889302b61c415701e8a7c31c50d55e242aa10fe87889d9ba01944b01820421360fa81ecb540d87ee1fb5890fdac807ed63c4a69f61c3f130e1f8a070fc64387e341c3f180e1f8b83eafa41f57ce241a8011e04601e773047807023c08f11e01b88f02380d721e23c08d11e01d08f02444781201fb5cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0] 9 383 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x3a1f511cd02c8e68160700ca035a0231b86ff0dc36a06c3e5835a01c1a4d730ccdb40666d863336ce199b6a8ca9a786337e8319bf218cdf98c66fc4654d2e319c60)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x3b7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x8c11a4460ae9228b4e1145a748a265a4016c6200b629005c2489138a40135a2009ac90c26cc84014c4100d71f8b4a0fc4ca47e26544016c8200b859004d70802e143f13281f407c0f61d9c7800183c0005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x14460b8903cc2481db5240f3111c75fc8e3630481db7240f3191c76148e3b0c471b1b238d8e14460cc903cbc481db2240f2f91c75cc8e361e471d82238ec411c6c788e3aec5016b72685c692076e09e1f06471b1f240ed012076e49036764a016c27005c92076d09a17844c9b2c240f3012c69f48e36244a016b24804991c763c8e3b26471b27238ec591c6c888e3640481da2240edd1206cf0903b6c471b1a238ebe91c75e88e3afc471b16238d8a11c6c5c903b66471b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0xb132e4481e57238eae12079608e3ac2471d622b8c6e1207954ad2564471d5e238eb2156491ca02dd84a016a240f2b1326caca825604a0168238eb411c75a48e3aca471d59238eac11c75688c1614451676228b3b94c01e07e2cde528005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (55, 0x1b07600d83b026c1b19360ec39b06c74d83ae86c1d75360d881b07610d83b186c1b23360ebc1987638cc3b1a661b2434075e19634fcd733066a1da1224b5b1a465accc3650681ada3380b699c0510cc3af2661b1332c6aa99633d0cb1ab46480bc31c04d1745a5cba2d305d169a2e8b4c9882a34ba26585d132b2e8b4d9864948ba2d2a5d169630092317e48f0bc2d8e4496eb2f09ad9744cbcba265c5c011a2e006c16c4818b40c5659133c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x448ae82244681122c20f43b067a1d893d0ec51e86c84f43b287a1d953d0d949e87658f436547a1d903d0ec89e86c94f43b247a1b263d0ebb9e875ecf43af87a1b153c8b489e45a48f22d267812453b8b4f1dc5a7cee26607716a03b89989da4cdcea330e6c1d5d360ead9b07580d83ac6741243360eab1b07554e717806c1d5f360eb31b0755ccc3ace5009c83900579c62798ce02d25d16722e8b3a17459ccba2cea5d16702e8b388fa01dce10be459076c37c9039ba1990a601f26d05f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1f84d84f926807e07973e80089f40040f90ee07b0004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x22e57b4ff4e848a9ca544c245a2203fd0f02668675bc42aa6a20e0eb909122c83823741001d20400b500332c7f996d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (45, 0xab8f595504652a82b9153380ea831f354274d29ea4414f96aaa6f20652a9ef2716acd4913cea3d5594d72ab288273543a0b29f00b35041e1a7c0a7538b38c9c5aec4f07f6276341538be3c9bf5be4d758b2651add2eafa698bd2f4babe925a35212bb71694d5cf49fb87a493ca92308be90033747a013a3b1ac51b08748b971145c592a30311d1835f681002e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x637271aeb4f558bba7aa6eced4f18a2306e65d8bbafe9c6f5b4f1b92b0f362588c9d2c3cdb961e68d2ffa2858496969c59dd4e2d7d27842218322789c5f25607b78afbac757fc72ca6f3cc4c5ed92fb957d7be712bc3dbc5d8bcd2e334b12d1a9abad3d65cd4b92e334a56eed94b656085abb662493c8d680adcb3038556e0132cb2bc51b081eb170fc5878dfa4fdc41249e4eaf053e5701f4ab700bd58c7668d8468)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (90, 0x1ed4cdef6a6717b50613d48215e05e12f23e8978146bbd08695e8434ef31e947817843c8fa35e2b3e2f028d6778bc33bc5e31ca9318ef17a677581bba89bbddbd2ceea26eb76290f3ac85d1d44dd4e9deb37331efba31b25d18d1ce663e274ef593a31a31ceb3c0e668fc72a4b93792579bc956ee40b387206333793ef1c6ea0ee2f42270a83a2fbad117dd692bfe3956b1d3c382dc65bfd20cde27495f72b3374c2d1b92976db1a1869b8e3b590515b5a9f0d50f486cb05ab590509b08834d4cb106bc5592fbad2dac828cd369bf6a96b03529fa9a6d25ed2b66b68b69d337bf41249e50d0830968416133c14619d0a5cadc02d66f78db31009158c87ccb02ee65022a328115d930932c7039a640164b200b29900668c7039e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x4022e860114eefe10397fc86c4022ecdfc2070ff90d27e9e803f4f409ca931cffb24f7fd9063f8bdfdfc5efcfd30d27e9e82395262df82cfefacac27d6558bef6bcdf7b606facac873ace4b9d6785f54ebcfaa7127c9e90be4f695f54ecef93d207c9ed23e1af99ca92e8f71a94)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0235
