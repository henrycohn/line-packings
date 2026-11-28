module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0553

private def images : List Nat := [
  0x8a309ed440c0129847c533100cc411f2540c01298493d316cd63838e920000228c26c10e3004c712334ac4c944043a56e22a6f008ed44040339849ad313004c712514ac80341429b50f03a290106762880339429c10d009523222f2b4c0121847c55301848741a55ccc0129c48cd89008cf521a58cc48934062ae0e01a0d121657c98401a6e441633008c40a7153e0e9a40419d8a300486124f544c0129c49458911804839899ae0674c405a48c118049b94c8a40400a2c429e7100cc4122f54840231068cdcb710029b10a89d80228c28bd12118044418e9ad02548c08b08e0094c321d3894061226e541a530048611f25461358dcc3a480118048392c9ac40339444cd917c9428b0c0224440190a73251008cc22173740c0121848494f849c65b040226137196c10089118048394c9a400230464c5cb018488364f2ad0684c405b88c98048611d051c4a93c043c52c69a131012e229c0228c29c50d930804c44672c0464e2972c67819b31012e2284023a069a56d01191129277c9c91ae122b4c0799b310130229c0228c28c90d81a4d008af429d020133119ab019b11012e2280e20131119ab100cc512714be2e20133119ab100cc4123253d8a202323090f8a8807c8c243440339449a59112a51010e96392c202323094f918048394c48e060126e5312303a6b119256c20674c404b08a999d11012c22840232069a5cb00951301e923006744404b08a008048298979c40331049c54f808049218a79c403394484d89638804cc4682e2c20133119cb00910301ea2300c20131119cb1008a71a126240012184741477c9028a8c02300453c483b6501224f010f153002338885ce0d039911193359612409ea3008c928807c0c24340a201f03090d310029aa086bc136122f428e36895330229238c40098a921f19808a309ed44180228c27c9108808a309b2439a2448c08a88e899d3008ad42a2c9bc0419d48038c28cd48694c8102126114f310028a9c8934c8101b27115111006931cb8a602448c07a88c11006929cc8a642440062adcc3100262a0893e26748404b08a020469418e5944c20251719699008a309ed44240230464c56e9008a309b043a40228464c58e,
  0x2004882a6d3bd020120f928ed720409c18451cce8cc022b50a64e2f0106752004648464c56e12213018ab7314400a50721a70115211931638801224a834ef2004862a4f3c48012a4c83ce9610068cd0e58cd09b4022bd0a129b3302292380474c464adb001191119335b804548c26c10e336711012e229c6012715312312a51301e92300464c464add001152309ed440ce9c4404b08a12212301ea2310201270629e7408048498a79c04544464cd8e12213201ab33804649028b8cb20048931d051c487cc805c0cc510028c9c869c0464d028acce0115240a2c3384884c805b8cc328406cdc44c412511f13312312cc08cd0463c0e309732220d138c05cd046444c302324114f899b31012e22a20230464cd6e8808a11933638734add02b4c03ce2f628a8100c20110a73251008ce82193594c400a2c42a4f90951301e92300a2323333923308048218a93c4401a4c72d311100663a0b4cdf289d4c1a480018489b60f2ad40238464ce0d01193726271acc20124a6262f99a0d008af4284401a4e835690308a9c50f38cc0129c484989118049418e4ac047418992c6793229010e35b80463a6982c675008c1193374040339448a5921008c71a295cc1058dcc3a480]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x383928cc6660c0f5831231c464a40808c510118c3123185eb728b4c6b16a2062a19984a3d6040520008184050ed82028a8a0a3e0e1a802618184a3d688c93f10118e1e25202a3928405140a8e6a1c1cd4363030607ad058a28160ed81628a83ca3e0a9a800b14802406104051e0795c80c3a2c1628f0207b3030c8e050ecc042fb8040c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 6, 5, 2, 0, 4, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 6, 5, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2744c84e8870d6ee61a69c03020d84c71e098e3b931c0e2ea12c4c77e898efc995af833bca46035e4cad81195b01263822656c18cad83995b0531899e4c71b898e3a148c222742904c71b498e39948c880aa0ac4e84702a7cb931c082638184c7028c07d1180fa1301ab85e3a58bae56131e312918404c77b898efb948c212745304c78a098f1813a23c263bda4c77d8a4643054d780a9a2a4e89989d10f054d5b263b2a4c7744b19099233062de58a58c794ad9549233032a04bc4c6a3c98d4b948c272834d44c6a3898d4b054d722746904c69dc978fb12330a23824c45c61484784908f0b211e14423c20801bf8fc2d01e83e03725586e4ac8ec7961c1c463725546e4ac0e0e241c1c4a3725446b8db8d71b9),
      (96, 0x2634f04e8e051ccf493a3f4462e2871508cde51c9bca3d37947c715028e2a0d9bca2337945c6f28c4de5191c541137945a699c442a3be9a6713452572151d08d8d6a85477c3e4b428a4ab4d87891b1ad835bb948598851495c1d20bc3a4176748291129419d20d2433bf88597f10092720123042cbd482590d04b2120125c3e4b707482f5009261f25a240245c748294feb0d9fd61a3e4b9a748360f92e49d20d33d649e78cdfcb794d1501063b31fc748240978b91092260a8eee42489c849129003812124846f1c0884922909243378df86f1bfc849209bc6fe2124887203f8e292c9bc6dd38a49e714950de36c0d716434cf2015413cd33c918106d0a9d8c6c6ca42a82713a11a301f406c3df8d8d9b054d75),
      (96, 0x27428c8050109d08da49587402bda4e8a4c9d11d2414db12aaa04e89949d10e9d98d54829b24e8d1d350cd9d862921272a424e60849cb10939421272e715080e2a039c541738a81c69a74d3141d2495732638f24c703d24ac3131e34263bf64c774c98ecb931a992634f26f2f20de5e11bcbc137946c6f28a0cade999de9b492a56656f7098e0924952f32b7bc656f7c98d4d1bcbcb37978c6f2f14de51d9bca30401ed0803d98de5df99dd022638206f2f1d2e3f625c7ea4a8cd04c71bc98e3a948c89402812803da898e04931c0d26381692562524ac4249530402bde4e8a6c98f14931e32263bde4c77e0a4643a414df12aaa64e899d208d0931d96263ba44e8d8498d48131a9829191c9053749d1a4a4119f),
      (3, 0x80501924aba2015ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x36366e1535d1b732c2e6ac835bb9a98ad64c08393623f56a5720d78df8ba84cb52b92433bf4d2a8b19e60cb369b25fd47c282b002a82aae6b3b5cd672153e5973599180fae301f54603ea4bc74d178e972f1c38603c64bae5734a9f567a13ad0abe17f52cb3cc1b66d366bfa96d78641854d770a9a8815345196fbcae6ac2644d58b9aafc2a6ad3226ab5cd5749f15818e26ca7c5612c6428c5d074b79632a02ce61016854098582d4ba949d6283468bfa97578643af0c810a9ae2bb8ec57356d2da65d4f8b824bc7d48e09b2d050a5994b0282b2960be62bc783563a7615410d55366981071200700a80c054e0408f41f151aefca5276146bc028d77f141598282b102a823a8578550af04a15e053e2e2a77220),
      (24, 0x70994a282b2560bef98106f301d96cf2bac50563ac17876f0ec8de1eb59e576af0c856f0f38b05e0dbb53985504d5cd6f66041cc2a7629b1b2a0aa098b9ad14c07d41b0f7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x7b40a27ac9420197e96f29e61004cf95bd1ed024bfb1557eae56281b8d60cbc2292bb200708fd5d3d2ac870a06d97b3fd4281951ecff4a09646412c88281d09f4005be56f37b4038281b61ed00f3da01d7a628af3b8a82a3bdae692645257e151d04d8d6b05477a5cd23c8a4abcd87899b1ad935bb96b9a4851495eb623f674dddad78dfd12942b4acbf433bfaf1b90500929a012345cce4682592d04b2489525e75dc46eebb6100928ae671e402464b99c68feb0e9fd61c764da8d0abe5d77123a6f493d64a2e6d090b794e1501083b3200e5bb08978b8ab1ae30a8eecaa9bfd1495f100382554e0a9564350092aaaa70640246aaa9c1d04b2520964812a4b87203fcecc822aa7184024a8aa9c5dc500f12f174),
      (96, 0x12abe1175164fea83b3cd9566d5aabfa9697f52e2f0c5e4829cebc43e04aaa92e67fd5ccff2904695733f9ae68253faa0d1860fa1f22c45d45d8ba8b514a4ee26ea38bd8ac17b152a522ba234a92fea5e5e18c4bc317120a72ae68115cd01e90468d73405c3e4c35ccfc50c9e957887e2f10f65290150ba3a210bb62948b0555070aaa0f0505188a0a2e402836aaa0c55541ca00f785cd06292568d24acea4959b839d85073b01fabb38a06e258331c8a4af02a3a3be56fe140dc0b064c514957410e177cadfeb0664160cc7a292ba583268b064cd60c9940c7f7583260b064bded0068a06d7140ca6f6803904b23a09645140e82f95d0ded01b0a06d57b4070281945ed01b9fd61f3fac3cf95df1ed0283e5744),
      (96, 0x921089224a5d786302f10fa141461073b0c50513a49579141d8acf247850512c86832492b23073b122ea271fd508679a9ecf24817862d2f10f45cd00ab9a0ad349e0c793554d2784a521d17862c2e681b4d2b207617d9664828a0a29554e969255dc50763294875141450aaa0c124ac7a01416492afa2557c59b4bf2014145cd0a692566a3aaf7bb26a266d2fe90538c4aaa7ae68045cd05276635d20a70ae681a4d43847618ad553a7201418554e9e9255f04aaf71d98db40282eaaa10924accb52b7d4c50769255eda95c9a62833492b311b9b69a95ca2e68238dcf46d4ae59c53a6a55909554ea09255e955421ae6830401eec803dd1007bbafea3f141458805069007bd2e684d492b4a92567924ace0a0ec7),
      (1, 0x489295)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (81, 0x45d4559ac4142f62a9786322f10fe141465073b04165760587e30595dabc32241654d0a0ad205953028288924ac50a0ec48ba8a27f540d9e6ecaf0c565e21e4b99ff8fea814617b299514d1344ae26896c4d12c529196bc3151734092e67e45e21e0a520d14a4660a0a23389ef0713dba0e75fb3cc7b141560699ac0c07d2978e9d2f1c3e603c5e4c69cb3cc7e5e18fa153515913554c2ac1301e2cc738f93e793294aaf5e18f4b9ab713e8c3cbce81529562282ad87071f8e0e40301e2b185c893ed76178e2a9419092da3ba50646cad78394190a9f760c2a6a14a0c959315c0712d98bc7519c4b62)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 6, 5, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 6, 5, 2, 0, 4, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x27494d5196d795ad34151c982a39b510a12a2142944284c0c3244e43c6010bea1c1a683632186079c0e0d7e1b1b38303cf854d410c29221b27826e06d870ab70e13b3430ef2802785004eba009fb3f14467a04e4e929b030c8d390f1c042fb4dc0dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 2, 0, 4, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 5, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0xa805cb500b629a3e85343a5a580934b00f6a017f52c05fa580a3500b9ea016d5347cea687474b01129601c540300a580b94b013a900eed201c9a690494d0f66960cdd2c18fa582c74808a29611cd2c21ca583fd500b92a016bd347cca687434b01169601cd402fda580bb4b013e900edd201c7a690474d0f5e900a2d58d1bab083d4b0642960b2554414a98fcd4808929610ed2c1ffa402cb500b82a0169d347cfa687494b01229601e52c064a580ad500bd6a017cd2c05ea580a1500b86a016a5347cda687454b010e9601bd402faa580b74b0136900e95201bea78c814d0f62960cd52c18ea582c54b08d290103d2022da404314b08e29610dd201fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 6, 6, 5, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (91, 0x165152ec47535d5450b113c57117a2c43a5dd5449b10dd37b4c56fa44cded317b10cbf590362de1e55b0601b28a95623aaaeaa2f5889e7b88bcf621d42eaa26d886eebaa89979a562e6b72588664ac81af6f0f26d83025c45e5af8e7d6a4a76c4369da929cbb343f675a66c43275bc3c5b60bfd651536be744580e19b113fb59036aca2a4d88ea9baa8ad62279ae22f358874fbaa897621bb6eaa251d20d9b9adc562198eb206b5bc3c8b60c07711792be39fda929fb10da56a4a7898f19d9d698b10c9b6f0f12d82fed7c73ab525435f1ca6d49505a5a01b3ad2f5f1c86be39a59454caf9d13603876c44fe57ce7db01c455f33e2b449f57092fad127b5a2a86b206c8dc95e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 6, 6, 5, 2, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 6, 5, 2, 0, 4, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x182140f1274f624966b113c78213bac43a662494bb10dd58c23831e43b6308dfb10cc17f0326fe049e143b5b60c058214071274de24962b113d18213b6c43a8e2494ab10ddf8925270c454dcd6e3b10ccb7f02470a1da5b0605c109d98a1a0b0236153c6ccc492818622aa9e4d658864fc287656c17ff0428060461fc08c6d4f1906fe0695fc09b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 6, 5, 2, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 5, 2, 0, 4, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 4, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 4, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 1, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 1, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 1, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 0, 1, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 4, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 1, 0, 0, 1, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 1, 0, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0553
