module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5.Block0081

private def images : List Nat := [
  0x339731023461102436a60464a23804548c27d5a882a8f880834cd8612215301f251192122040556e33140231029d5c68284881013a38cc5008c40a7471a121220402eae33180228c28be8893004518547c910628808d0c2449eb33a820464c22242450c07c54464048918157a88c530808d04674d313328203e4a2206bac26e4180460d33751903008a7c9428d0c0231260090c24a8f5440234248aacad7a5840468233a6b73133010f1a284961011a184a93e2c20133119d55808a8d18f38d337a8808d04664d2d820559180453e4a201f4119914c54403e861224d8999300975720803090e849a55d40233a089acadaca08136a0339656c9027d0c022a33855a241dea200c012184849eaa2e6e3468201189719941023251100511948cd233bdc2440c0ac944620ce98811a308a7199310234511133322203e8a220c2012488a9f4698024308fa4553819d5101336114812a460468c238c012184ac9ea8b0045184fa49107c68a3cc04624603090e855a55ce71a30690114f3b08014552451e7a29f1010699b0d24080fa308a89e02448c07d144618402411453e4d608809b9068556e310136204aa4570338409d1844180814e0453ead4c594010ef92848118137288ca466e330408d14440d3464dca200d09b004309eaa220e59a00136b2412a2929f1011893cd2c880877d1429090a7d004644e903091a095279d13338408d18453a6660811a288872593010f1a285103089999d558d12128c08d184742a6708099b08a981844c44aa3cf31410da808a79e20511f41224d3c2424180fa288c9980261208a29e39d1c9640c0228159448a79c69654c20410c22a4fac048301f2511914b26020d75719c06113312a913c046055ca2326941840929c465230308124308aa3c0492ab1624677c5eaa00876c9029b0ce0097582084700ca1520d44aad84c482adc6029e241015940cca8a086cc0672ca69a200136af51193338025d6082449253ea0121a7434d0102747114e600861515244144101e861a12ab8c01309044954abe51128e9610117caa451da810102301b0511d49c9e8a09478b0809b615120ef5100ca19c404e08129023020e511949b8c20410c22a5574048302b251188819c204e8c229d4330408c944431c68004bac904700c25c088955ac0185371110aadc23026c411548b8460518822a51600c2740889556b118107208ca4e603098e222155cc460398822a91,
  0x5004708cb6c248328407d1899c4a28180daba695941161269a3ce359880131527d2295c1b5919c4009028180dab9335944e301756466929e919bd440090d1d5335b880341ae610099aa9138c440194caa67179e8f94542011893c5f49a8402312051192a0cef820c2012488be8d5b80461851a29121cd358b0c0229e610090451f26ac460120e9a6ab680467490b2b6147aa914098401a4a011c2355b092006121d02aeb360046829057ca8c100d05113373295835723388012006754482b6125008c889477d2481cd2e5d406834a79a591a004a794738b135019cb28d3372ea0341a581a4d009f44288023a6a60cf1a220eaa4043cd8a1008aa39871a6703004a8126963ab4710134c1ab19c40339049c58aa0806828934b9945d5b01a40474ce053e2813080348c40098aa3e334828a24a2919ded8a28f509b230080818556c9e55a40e30a35695734d650689077a88004544a3d233b653011ca13606450f47c5b20090b29e557b6001216504584a4ce34adce0120a136464520c754043cd4811880139919a935a008c50a6e322009b08ea9c695c25443c4a3c5840518e980878a902040c2755a55a66d956077808a48db47c8f1011491d192880877a902ab1d3010f152040920547acad3c64023142a38c88020613a655d52c30804951ed42e039a571a008c79cc2012488bd4da8206709056ca8a30804849ed42ea7a452f9004a694748a573019cd28e917a660331656008e50ab0322439a62ba80ce695cca4c043c5481094890091a31c612215011f2530c683aa01364851050448065d5cc2090a900cdac1c433a150113362842442a032e6e6100e3408c1a674531d3490158184a0008e509b03224ca3a6021e2a4091493c4a3c5840008c9984fa2910031d3010f152040921e251e2c200023408a7c91463a154900d9184a7caad3c404524661008e855a85ce149acce1a5840024f69e202292364a91010ef5204ca452021df2509948a4041ae6e31a0da88099b88aab5027c8c022a26756620262c229934c4043be8a11993a88117a88833235101f251108a3e2251e6c201548bc043b64814aaf889474b0809b8804d4468356674ea012db0411f2409b501a0b2808aa18517b512ac1026cc0672cb251011a98486bccc8cc025d5c822a55780834c586]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3240 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (96, 0x5883e1e0f71888671c76406f2219c89d473a4711e0a2e707f3a8e949c967b8e4b3da2c3e45161f218b0f998c0c828705ae5382d0b1a041fc92c8286e63de36aedc9a9620cd020f86666443241e218e0d50c0c1245f5ae52fad0b1703b08b81d7c172b082c99c8964ce38b6227c172b032c99c795d01d0ae80de553dc6299dd9140ae18a056f84f2b7c26c1e212d991092c1244683542219c78a4f90c527c7c423bb220089f0fc40c07b1e9c3a8ece1c47808b0f98c5cdf843310f51bc7670d63b385ce0ec33112018c75f0b9c194587c7e2c3e3e161f2f0ae3c0446df84293e6313acf709d67b4491d7c23706510b1ef07c3b083e1d7c1d8ebe0dacf7060ac5c2e562e1459ee0a325d0517558241d8411152b070e7483043d41620fe090ec2030a9581474a0042060011118),
      (18, 0x527c8a293e3f3b203a060ac21043a502b8f0511b83fa023b3846e0ec293e66149f2f13cae18fcbb727d58830c15819e844601c3a520c1120)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3241 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 3, 0, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3242 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 5, 5, 2, 0, 0, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (12, 0x4343571a96210d020fa66657243437218e0d54c0c12685877231c17585cac10b267204d848e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3243 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 5, 5, 2, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3244 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3245 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 6, 6, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (89, 0xea4630741f0b39cf3cdc834ace3334b70955db550ffdbc7e888b2bf15b1e7db702b655879e0983e8d6a968aa60bd1d3b05e6bc3d445d9ca334cf3ddb70e82d93cc858ac6935a0d91ad06cad6873e4595f43550101a679ecd058d26733aab360d9594bfe4c93cd4630835b10a0516c5e9ab62f4f609606b082d016c7d40c12bea561ea12e4accd5879dabf0b435995742e4abad7255ceb92ae85e1e78ae4aba5767284b92aed599574a60bd0d6c79e2b63cee5a8764accabb5565038b13942570764ab0f3d9307d40a1334255940a2a163494c20d6a40b405121ff284cd19165e9e8b2c0d4f2ff92760d95365572982f4d4b33aaa50f3512650388f2f4348a317a3cc07d1866848c33484619a3230cd4d1657d4882ae7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3246 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3247 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 5, 2, 0, 0, 4, 1] 8 191 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (50, 0x248b1f4fa3dbc91c1c9be8f722470722f7271c903be74698012163a891e3dc7838d2fc717fae34bdf318101c7b938cc582aad94c5c51577b78908e6445c3ca1d14290d11d085996ac2ccb76108c25072a43829dd8c0c2cf60250aafe1adb7ea57ebe8f6f5f25f88fa3dc97c97dd3dc9c6de68084f42ad5761611bbcfc8dd8582ef340d85c956ab9cf385e05472f02a3e7615d73bcfe59de7e4aec2c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3248 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 2, 0, 0, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3249 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3250 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3251 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 1, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3252 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 0, 1, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3253 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 1, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3254 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 1, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3255 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3256 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 1, 0, 1, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3257 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3258 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 4, 1, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3259 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 4, 1, 0, 1, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3260 : ∃ w, groupOk (mkPar 11 5) tab11 300 [4, 1, 0, 1, 0, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3261 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 1, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3262 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3263 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 1, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3264 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3265 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 2, 1, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3266 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 2, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3267 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 1, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3268 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3269 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3270 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3271 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3272 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (96, 0xc596f26249d03165bd18b3c3ac49c9561cb28f0af977821eeec10f77d487497028b1b7f5894bea2ac5f4d16af6f363577091abb84b5d8d15af03a3d763458ba13f3dc8badae45d75723df8b80d2b5b4d0fedc3cb76d3458b699c755e1c3ed6b11b57708eb42e66d48749276e15d467204abb8425991c6eca7e436288b8abc383d8581a6bc8225521d2c9db9614edc8164c1e795e4114aec19e5517c02b4b11f57708cac0857d518022aee0f7544003a90e9354874a276e2913b7181a8a5c95057c629e553f46717fa0af935196c129ac0094a2fc4a441c9ccd90aa668a5144280ea347c05123b1e84be17415f0ba0af87cfc1cf2783a893b77ce9c30024d8060e6a0e8331775699a6c14c5dd665c7b952e3dc7971ee4cb8f7225c7b8d2c39839525844a92bfa50082d261a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3273 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (8, 0xc71988e4475771c68b58e3397c6bcd55b879e71af363723ddd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3274 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3275 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3276 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3277 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3278 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (62, 0x3368c8bf18912f745e37b5dfb3d6b523e93ea7f33b74795c247c63c05e188c3ef2224a5a22c7bb0a25da4449eb2322760fa9fac8c8bd641d0ea1cb07490743a48c8bd08512e7a224f1e230f8f1163cc3ea74b4288a5a144b968893c93960e3c28971e14477ceefdc576e8de448970971bf829aabbe77ecde4488eed6a4770b523b58bc5d83bbf6d9c2476b178db21e02d83bf66bde2f3589aabaa78bcd4ae37e9e2f1b491225a21e02d03848e7ddba33a10af9b41d0cc2e37e59e2f3289aab923960)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3279 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5.Block0081
