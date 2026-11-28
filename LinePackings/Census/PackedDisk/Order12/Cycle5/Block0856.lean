module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0856

private def images : List Nat := [
  0x33aa20110c8d952a90137312ab44e302a861220f2b65641a0a1028464ecf04ae6121cd2ae14332a20120a7d91299011b312aa3ce365a602384bac0c83a6b69b2240094f30056612aa7c6696008e30a6885eab3ceb68a9e40090d02897a464919ded33a020110c9d95491a08101a455a8f100d2512ac4c6ef3228012a169b08e619c400a68a595141a4a101e465a9101a0a1228d2be5623aaa658138a046619c400ac89515133ac20110c8d15241a0a1024465a8f819c81024455a8d332c20120a7d11291815b41ae48d658090e302e464eab14ae0341554b88ca1817941ae48d6512a860120c4cdd7b00546126a79e299008811aeeaae0db008e30a68836ab61a0400aa8b3d5371a4400988b455561a0400ac8a3d53919c810284546cdb808811a4eaae0db890e302a46466ba9a0400988b3d53b1a0400988a3d5330056712ac8a66b75a60230d1a284875660230d1b28487009030aa8936eb40952301e4856ed83aa0230d3b284803a0a232c919e7471a0400988a59535090c202c67567150092409e6856ed9009040ae672ead5090c20226756d3a0092409e682eed48e6cad9ca200d048e6cb51ca200d048eec9d1ca200d00114fb522d38d331a674b32260114fa0091b29f348ced58d2ebd60c200d29b8c400988a5951bb8c8102045524d3ced48a9e40090d01191b526f38d2b58e6eada0c200c8448ca101e465a9175cc40098895151151460120c4cdd7740c400988a595368d70bd64e200c8040ca122cd2be938204e302e464eab05246121cd2ae16355820120a7d9125466023055bb8c8b08136122eaad27638c400a68a5951940c8101a455a8f838c8102e45524d838c81024455a8d1aeb3b39260119164ea02384bbc0c803aca2328919e328484e3016465aa9041ca232c919e7492050301a4756eb48e968b264019cb321e012a56ab0907190400acaa4593596366be88100d2341c20110c9d95483892302e2451aba28881024685daf3bed38aaa2011899009033af548d6db005571a706956924d2eb540b6c0c205a668544d2bd0aa9904009cab45930522a95c4f2b506042eeaa4833cd8a79e34b2a440090d159c40190ca4950151e0349574c08c2393285c0b6d0c223930b540b6c8c248d70addd23008c70093b32b138d2b49e6cad9ca10090a8d704ddd23008c81904009cab4d95339820124a8d91450a0401a8e9a59655a2023053ab8c850a4401990aa5d6ab8136112ab44e3901c811ab0595b7a01c811a50595b73be56a2a22011891aef3ab92601191102d033915595b25326023855bc0c879e768aa840090d0326233895bc10a9d8116112aa3ce3702cc22a7138d35,
  0x1220a20246652ef0114e30a286deb333ae400988951510118811a4e5d6170114e30a286d6d333ac4009889515103091b526f38d2b7009030aa895dab100d4512ec4ce2f6ac70bd64e200c8b00d56126e58d31132c60110e5d612a008811a50badaf5090401aceacd91a09040194eb4d9190910301a4756eb71013b312aa44e341a4a101e4656d1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1de5141de5131ce7c01ce7bf1be70607681306a56706a5dc1a632c1a632b03bfe510e1c604ef13195d7c10e1c518a63d03b63b03b63918a63918a63f03b63d18a63e03b63c03b63a17073e028af00e36921290a816621215f52414f0e610e1c70cd00a1290aa04df4004df7913e0d91290a910e22011752b04ef3711750f10e1c80fea8b0e3ff40adfa80d47770cd0270adf380adf330adf390adf3c0b56a60adfab04df310adf3b09a21b08a33408a29708a29608a29507635506c90004ef6b01d06201d06605c8ec01cfd601cfda01cfdc03bcd003bccf04ef6400a44501cfbf00a44603ac5004ef6e00a43e03ac4d03ac4b03ac4f03ac4e03ac4c028aed01d06300bb9d01d06700a44a01cfd500bb9701cfd700bb9a01cfdb01cfdd00a447),
      (32, 0x271f0518a06718a06918a06806c92b0e3ff826f5110e369126f50d25e2ce14f0e30cd02904df570cd00904df5423723e24f7bc236faa2277540fed7a04ef1e0ff0a621f6cd1661ad1661ac04df2c04df292077c61ff7240e43841e4aba1e4abb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0x480c84480c85470be3460bd33fc3413fc342458653448c224251954251514251ab4251b439b6064237944238cf4238a14237764238c442384542387142384942383642385c42388442385e431d01431d04431d03431d05431d06431d08431d0731a9934237b02f15712e17ca41a9962da5ab4016182cef982b234928dbaf2942f03fc3432a90933fc3443e8e153d4f9e2cef4f2cef4d2a90953d4f9f3c711628dc093ba5e839b6073ac7fd386e9f39bfcf386e9237ed5928de5328de4c28de4d28de4b36cea736cea336cea6342aa03264133264143522b2342aa433d04c32641231a995303cad2f15742e17d02da59c2cef4c2b23452a90922942ed28dc0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x4d28564d284b4d285b4c9aea4a36d64a36aa499c03499c01499c02499c004b93ab4b93a84b93aa4a3732499c6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x523dc351f3764eac376619b56ff24e6e97ee5463875071e06962e16d72fb4eac3e4ebcc361c7d96d73034ebcbc54688a6ce69d6619d26b62046a95c20cc71f04d53b6964b468672a672feb6729b16619b362e0325d9dd765d87062e03665d87162e0375cb9255cc0ca61c78962e0385cc0c965d87262e0396619d162e02f5b9b6b0cc71e04d52a65d86b62e0355a39d35a37d552322852322252322552322b64adb464adb064adb363568c62dc4f62dc5062dc5163563004d50662dc4d60a73660a73460a73561a25c60a6db60a6d960a6da5fa0a15e20cd5e207a5e20795db2ec5cc3fe5bae085a330f59a09c59a09b58a07f57b2ee57b2ed56ae0755e39754687753689b4f34f9523dce51f38e52323951f37d5073c04f3f384eac354eac34),
      (11, 0x769d707516bb74c4e44eac36731ffe72654e523dc86d73974ebcbe71420370485d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5a37d382c4da82c4d382c4d482c4d264b20364b1fd64b2001661d28073e38073e77d6ab11661b304df307c6a997a2aa38769367f673061a2597a2aa60ccffd86e86284204385c1f484204458a0d35db2d65cc3f95badea5a330e83202883202783202957b2d957b2d856ade878eebc78eebf78eebe4f34fc82c3e851f3924f42f351f3818074aa4f3f3b4eabf04eabee7a1a828074785d9dcd81f1b380746e7f62e78074745cb9125cc0b861c78380747b5cc0b678eec46ce2ad7a1a867c6d885b9b570cd02e04df5a7f64c47c6d7b5a39c95a37cd1661d17ef20c7ef20d7d6aae1661b104df2f7c6a977a2aa279e41579e4167b22157a2aa50ccffb79e3b45db2d45cc3f85bade95a330a57b2d706a56556ade778eebd2b233e2b3b0f77f39a),
      (58, 0x74c50e8a3dac74c50f4eabef8b8e1174c3eb74c3ec4eabed8a31e48950da82c3e751f3774eabf17a1a85886e6a6e97b6886e55886e717f62e9886e6b4eabf34ebc9261c7d5886e694ebc91886e546ce69c7a1a896867346a95050cd03104df6b7f64c6686729672fe86729ad7a1a838074795d9dcf78f55280746f7f62e88074755cb9135cc0b961c78480747c5cc0b778eec56ce2ae7a1a877c6d895b9b580cd03004df5c7f64c57c6d7c5a39d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x901f538f96538fa05b8f96528fa05a8f96518e8db18d1f2d8c95998ca0258c9597)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 1, 1, 0, 0, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 1, 0, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x910668)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0856
