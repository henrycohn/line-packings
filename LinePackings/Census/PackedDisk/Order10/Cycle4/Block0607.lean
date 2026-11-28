module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0607

private def images : List Nat := [
  0x51011930ce48df251e2c1008951013638d048e06720409b08a8090e3024a230023288874e0d8c9c34b0c022a7170d2c3008a0246e8b0ea20000238c25410d000904094c3380234944639101100f920cc5440614d8e44165780924094c3426024102530ce900904094c339f38808c38d2b500924098e3420403e4a331230466453d233b62024902638cb7890c2025032de242880940cc331c2011315494403e51331238a46e930ea2004e890065a59204d82339255c013888cc4956e04e22339255b413708d04956d332620113153e4243080838cb12206011af5484a918047c589900904098e32d4243080940ce9090a2020e330d0710025b51214104019ab74c04530c29410e342640096d43c50910066adc954e20230e34b80242880838cc945e0230e34ac02349447410d64e20238e34ac04538c29410d045e0230e34ac0243080838cb030861215074c0c2184853e130484a220ce834008114f434e36c8081188e82e2a1100643993928440190e6440a1100643991040081188c72e2763e4a20048010ca1224d7c591310025b91201888129938be4d320408388a48d6e9c0ad300805325143ce392a20230e34ba6b80d2e3008c54a20230e34ba06680482be4a419e0128b19304a410066cdd19add161902010d04004a2be4c3398201131548c0641d348d65648c40096e4400414dc64360b1200d9188e82c4a03d062424d1015044987794d0410026bd5274120230679a8061308a43e51010ca1220d93cd0708045a592448503014c2384043a1251da584cc8101cc22804131c644a0b018881299193c4a410067b61393d478b040224043284874e0d12146011f164e2f51e6c10089101068494f6963370d2c3008a0088e331528a40414d86441cb121a0340ab9ba13034c22290f2024c5450f38c409391051da5848081188c72d52110064399158dae9c0a8302277b24a2a040744c40096d44a4d140c04288e92e034b8c02320e310025b5128aa60230e34b98a9808e38d302025153d0d38c8054d9143ce32015193d0d38dc6608044cd51730c400970449d2310025b51012011510ce64e13138c04288c448ca1020e23212320407308a84dc34b0c02280413d483424d,
  0x1188119f15cc48710065c5926100f944cb48c48810066add201148119f164c48828809b8cc0115040a4c33840341046494f80904019ab7480a2464f434e3300536110f5440614dd0435653004e611125454022046645d3300516111253d80238c25491069a081026e229691c26e3b08091011530ce48c128914f48ced800881199272e26710025b512689103024a23a20238c25490d5ce034b8c0231c6810025b5129a46e8b0ea2000e988d04956d700903095243586710025c11250904019b37454c9808e38d30919c40096d44240238c25410d332220112f5480c988ce49570019c40096d4404a418047c5937c4ea9306920004518487b613]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24280 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24281 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x27d7284fae4c9f5be9308cf02212e4a3fd8947fc9214b7214cf44669cc891bd90a67920b4923f78d07936d0e8db21a15e03934146e5330d0af2192b1e30566460acd8c15a3182b3a2f50382e5168bd411179edc093d68127aa0b08af049e9e093d28503008a0604140bfc28180c502fe8ac734140c04281814502ff829eab10ac7a24a2f41e6898291e1053d6a0a7a8442b1b09e022053d582158c04946488cd0c0eaaa20a479c14f5d829eba10ac521f90d03aaa706d1aa0cab8a1516202e0d485459009831210474414f6f829edc04a02206ae901e6a182920b053dec0a47c814f70029ed504a00e06ae4414f6e8250080357440d33fc08880829215053e060a7c081280101aba10221fe01331006774004ccc),
      (95, 0x6c679d0b3a620e6611fb4f2859d341e977198a281250608121d4cc5e11a67504090e45f58b03325b1f9e8d13d07a27a0f8ad3d389e83413d06a27a0d8891bd09282241ccc43f774c7ee0789e83a12504627a0cc4f41d88cd083e2c42234ba046974998bc13daaf48121c4f6abf0554c20aa9927b55ccf6abd84ca0d11a5d45f5894eb0e61f9e4c3ac34a758698eb0c00fdd971e4f467c5880f6ac31ed5983c9eaa773d44eaacf9d55a0399ee6733d942a8a79c52fe37d9d046764cd8cf41aeec429c7e43f6a649f5cb0110a333146c69a10cc6432198bc832b212632188c0a1806649d23377c5f588cbb6fe119dcf2cd31e5aa5acad3d3166b2c2b578a56a1ac891be956f1929c7e63f77ec7ee3c9429d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24282 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 2, 0, 0, 4, 5, 4, 1] 8 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x12c005a500ff4a01fc9600312808024c05149809c93013d2602824c04d158e6c8a17d5142fb22314543e2e891c5911e3d6a30606158e6a8a17dd118a321f173)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24283 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 4, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24284 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 2, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24285 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 2, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24286 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24287 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (87, 0xce2fa19c846ad059659036ab12f1d5ce0829dd0253b9fab44519682c4ad1d575a22a0b41645640d5328717660c92ca1c659438d32871b64023cc705a98a05830c12c608590be308d6889eadcd3f5b9aa8b7117d6e22b2d05835e1044bc0f59640db2c817255972aa773d950e7da9dcfa53b9e0a773e1688982dcd3d5b88a8b415dd68e8ead113b5b9a7cb71155682c02c819e59035ab205ad68eb12d115c5d8440b4753572d982d11445b9a78b7114d682c32c81ab58a0b6ae40f94e88529d10556016ea743e9567fd29d0fe53a1f8a8440d4e88129d0f653a200a743c14988228c811519024a105dd3e94727d28d4fa51e9c04c9378c5a6312b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24288 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x19c6c42d049568063ab4378d68245ad0de95a0922d00c8da018a2d0df05a0934d00c4d686ef2d04865a08d4b41181682332d046e6c0c2ad8185db030b3606186a9e02d51565a019cb5833d6b0678be3661aa781b5455b5a0904d22175a41fdb4031e680674b437e5686eaad04795a0946b4376d6824034032568062cd00cdd686ffad0ddd5a090ab412a9a018ab403365a1be8b4374d68239ad049e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24289 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24290 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 2, 0, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x1a01a6ad0e0d5a0970d00d49a01a3ad0e125a097cd00d19b670136c4ad6806a0b44601682dc2c829553b9eaa773bd688bb2d05ae5a22fcb416d96412fac828b5a3afcb44615682df2c828953a1f2a743f54e87da9d0f553a1deb4169d46409a8c81451902a9f4a453e949a7d2927208829f4a41b68b038c35f7186b0e30d6dc61ab38c3536f84dcdf09a9be135b7c269680708d00e09a01c0b841f67083eaa737194e6e237c2906d8b84dd216d3e93b36d165)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24291 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 4, 5, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x4fa5149f4a313e945a7d2894fa4eadb45b5c61a135833b718686e30de9be12b37c257708378ebc435d2061398393)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24292 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 2, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24293 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24294 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 4, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24295 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (81, 0x338be77ba0bd0399e22a562c48e9d39b5eaf741222324f40e67b7ba0930399f1f07c83e10457c1d89152b2e144ebc68d048a9586ca33f19467ec68d096519fd1a342e346854242638c85a0be3061ee832c58b2b7b9f38fa924a184a7454ac28a957f123a6a187489cdaf439b5da736bc5ee8294464937b9f2711926dfcd76bdd0537b9f28fa924df07ca3e0f937c20a6f8414a1e7493dcec7861d24bb0272144ecc2451e83e37305757dee820c0e6827c20830007f1f933dbf9af57ba08afc99f1ee7c83ea49e7c2092f84121ee7623d41fc7999f8f333f9e667ebc4d0a789a16f13425dd8f7bb31b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24296 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (74, 0x22ca06454a2f891d2c736c562ca05cb21ce8b281b1d3dca3aa09494ea1972bdf2c86262ca07cb21bf8ea81f2357b4e67aa45940e8fab331d3db614457cb159b8a945afe3d3e58ad1bf8f4a962b3b1d3dba3aa08bf8f54962b331d5038e67ad4b158f951ed7163dae547b64a8f6d8b164d280576500b2c58b278b1ee12025a62a515c48e97939d24736c4a2ca08458f6f88c969163dc63a7b8c74f6f8ea821253a8a3aaf8480ea27f362b16504a2c7b947e1ce8ea81b1d502e46af7c80ea1399e94733d3e2ca08c7d59d8b1edd1f568e3a7b6474f6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24297 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24298 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0x1123a3260515c949698e964f1d3dc27c7494d4e978e964d3d059660517c7540c9a9d2d3322be60516c7d59b3b9ed73d057660560c54ac1891d1b3b30626055fc464929815850f253a3a595be0f9c7c20cb0f3a466a74d4e02d09b97cf302b15f933c3e105e9a9d3b33275e60561bc4d047204c6e4147a664eccc0acb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24299 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 4, 5, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x50009c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24300 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24301 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 2, 0, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x530079a5079b4a0f2d9420fb30159a7876ecc05c698053d28819a5102f4813ea8e05c5101e0a203834407568810d50c21aa203fb430756860e0d0c1e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24302 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 4, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24303 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24304 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24305 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24306 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 4, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24307 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24308 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24309 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24310 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24311 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24312 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 1, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24313 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 4, 5, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24314 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24315 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24316 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24317 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24318 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 4, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24319 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0607
