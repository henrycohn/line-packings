module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2216

private def images : List Nat := [
  0x3204084ae4551ed310029aa886bef18b2975101371848320409c2e453ead9b23751015718483100262a8893ef13204084ae453ead138c05d6e464669040c25d6e893da5130c09d2e453e29138c05cee465229038c25cea885da5130c08d2e4549e9b8954300934b1d09b13571016508d0a99d6100938b148330809d2e253e29a9a16100934b98ab8914300919a98ea8912300978a98e4b27771014508d0638804cea685d634ba75610178184a6caf48204a200ce100ce51197acd31730804cee255227b9a15100934b98a308049228ab45ed8aa9761012408ce628808d2e2449e77caf46a04a200d0849026de80229e7308048224aa5ded11006b32ae5a67102046b51b2595f111006532aeba6710288ca5a2919df20388c8553338d776008a30914bca0e01848b41b2795756008a309167d250a0916300919a98e3004a711968cd3501848849b479577100ce511969a634011968393338d7571002ab26ab44e9bd5c65ce20231231cecc4d5c401a0b6008a3090fbd2505008c119d3ade0830048611567c6757b6465dea02412311804bc2ae9a56d819d7100959b1489b2a9011c35de060308ebcd3558cf14b2b371016508d0a0956300934b1d00308eb4d3558cf1b99d5100938b148936065dea02392311804942eeaa56d85dc65d660231236008a309117da9290914300978a98e3004861154bbe3301848742ed2aeb3008ce9220b2b6f4100ce511934c6d41008e41a155b6f23008c409538bed41008c819d34aeb73004a711968a6750091222a8f3c6cc100cc411538bed4100cc411568be929baa9610178184a008d25228d2be36008d0a224b2b5f6100ce511954ce3683aa9011879d9427313581016508d201153732a71a6f0009543224f2b6f03008c409559c5f60119333aa91aef07d1428de60231270091271a0d2aeb60119312ad13be889091430091b298e1d66c4ddc401a0b1a6ae5de0401a4d4095630093ab1d0b3269011c35d60601193b2a2919df4011d55326919e36100d0611d55a676ac12b710179184c8091230097a298e41a17100959b98a819d510093b31486de065d6602392312a91011899d9c61224d01a0bad9c4b313371014508d003aab11a056de483228f009519d98414aed01a0b4d5c4ab13371016508d003a69232c33c68a00954300934b1d003269011c35d6060313371014508d01228f011519d98612ad1011934d5c66be465dea02412303ad511a0b2b6480091422acf3c66c019d5100938b148036065d66023923100cc411559c5f6100cc411569c5f4100ce511959a6369de2a3d582011c9ad9c65ce202312300914300919a98e00912300958a98e,
  0x11d3628578191464eca3d5c20120901a17409537119412a97200cf6a25055a7161014408ceb55c65ce20231232004871994b2a331008c81914929f7a59c65ce2023123941026de80229e7011949285671910b30804c66675563928807d2e2441a72004871992a2ad1a49026c2c0229e7200ce409568b29201191a2856719123008c50916aba121008a619d492216011d36285681914508043228c8d9f201a1540956711924080434a8a7d9b020048332d48aa6eb20406d22454cef5100265a28a3cf3b2040951e4544eda204095de4544ed2004871992a2a3651002ab228b3cf31008a71a14921b7a2040bc9e4544ed928807dea2441a712257200cbac1cc928808dea2435e7652f1011477c90265a71011477d10201196408d55ba1212217200d59b98a92040adde4544ed12257200d55c1cc01156408d3ab1d001154408d79b1d032040bca84545ed310029b148a59f132040bc244551ed310029b148a3ed132040ac24453eed50914200cdbca0e7aad1a204c200d211804a22505ddaf8aad37a04c200d450916200cf6d25030048b38948a99330048838969a995018487424d2aef5bc2ab6c8ce200481180444a0eadd6d3004883894b29930184823a125deac110069214cb522f11006b298eaa6715baf5940cc2004801848b3a0d2aeb330804bc10a7d24d308048490a7da8d11804941cc4d6eb5c2f56c8ce200486c9027de8022a27628808da82449e7abad35c0cc20048110068214cb524f118049b98aa5a2931002ab148b3e3331002b3148a3e3311006a298eb4d313204084a8453eed138c0ada246266b3100273148952d1138c0442c46526ba008a408d69b1d011006a298e9a637952ef121478b08011804bc1cc4cd7530804ac10a7c9b76c2eba48ce2004850912200d7ac1cc30804b410a7c9b5118049220e5d5b7308048490a7d1b7308049214c8d1f711804941cc4d57750914200d76ca0e9008a408d4b31d09b2d1011477d10290910200d5b398a110064298e9da345008c408d5bba1295aab341c34b080308047410aa49b75008c408d6aba12308048214ca49f711804441ccadd720008a408d49b1d0110068214ca49f7008cc51115bba12008cc51116aba1231002aaac86be33320406d2e454e2f32040acae4545ed32840bd2646262f32840a5a646262f3100262ac8a3e3332040952e4545ed140c06dea474d2b138c0ada646452b059844ce2aa3ce3055844ce2ab3ce332040ac2e4549ed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2f51852f514c1ca47419e8401a31662f37702f5190126dfd22e9281a2a6814f213126dff22e9b91a31652e724c2d74a92cbab2126dfc126e012cc18a2a73da126dfb2b646b27319d273d862a73d029e3e50cd15c2864911a2a6719e83a19e83b19e83f273d7e19d382264ba51ca1411ca13f1ca1401e754423606f25b52a22ef8924117623609922ed031f419221e8f2201e401e6e8c1f66831e754b1df57c19e83c19e83e1ca48019e8421ca1571b67ad1a31641a316319d37f19d38119d38419d38618cfca1754e1166dd4158f54126dd8126dd714f1fa135adf126dda114e7e1085020f84df0e051d0e051e0d8d440cd19f0cb7810bf3b00abd4609cba20802d4078401078402060d67050c6c044fa803751f02c5ac02c5ab0182e70081a2),
      (96, 0x3a4afe126b4722e92e1a2a6f386f78126b4a22e9be1a31d4386cc2386f1a2cba79126b46126b4c2cc14739e9e3126b452b644637acb237a6fa38697329e3e00cd15e2864751a2a6e19e7a019e7a519e7aa37a6f819d319264ba91ca1a41ca1a21ca1a336e35623606e25b53722ef8a24117523609822ed051f418d36e814201e3036e8151f668136e35732f05436e35819e7a71ca4ac19e7ad1ca1bd19e7af1a31d31a31d219d30219d30319d32119d32218cfcb1754e4166b17158f52126b1c126b1b14f1fb135ada126b1e114e7d0e05030f84de0e05000e05020d8d450cd1a00cb7820bf3850abd4735c9e10802e00783fc0783fe340bb133096a04466c32f05302c58002c57f0182ed0081aa2f513925b520126e2f31e667309c942f375e),
      (12, 0x3a497425b532126be63c481d3b94743a27653a4ac63a49d61ca49419e7ab1a31d53a27ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x55ec0155e5a656b932466ffe55e5a71ca59319e8411a31681ca02119d37e19d3833eb55a3eab2819d38719d3890448c202c5a93eb55950c5ae545e3050c5ad04251c5324e1235d57235e3a1f44c52033b852eab951efb31f5e3019e83d1b67ac1a316719d38019d38519d38a19d38851efb602c5aa50c5af4f106b1ca2c722ecff4e2de545ebe6466f8a4cb7cb21e8fc21e902466f91466f884cb7d13f39e245ee2f466f89466f8b1a31b44da05743324f493aa94be0d64be0d84cb7de3eae4d4be0da4be0dc19d21a41e0984adb044adb0541e099493aa842d4a642d4b245eb4c44644648e97c476435466edb44646945ee0144646b43324e43324d42df0842d4a442df1142d4b041de3a40c6783f39ec3f39dc3eae4c3eae4b3da8063da808),
      (65, 0x5dc1475e36b45e36e95dc18a4331ee5e36ea5dc1895c38653eae5b4c9ded4e1b4f466cff466d095b23735b481d466d054cb3095b484421e9035ae666466d024cb30d4c9df13f39e75ae667466d03466d084c9df65914f619e7ac1a31d84da03c4331ef493ab54be1004be1014cb3184c9dfb571cf03eae5c4be1024be10319d32419d32654418d583d96583d99544192493ab4583d9a5441953d971a3d971d571ceb50c5845444c55444c8041fe0531fc755e5a525b62422ef8b22ed0825ac2f21e8f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x62a4ac6a67aa6b69826a68fd6a683f62a1aa62a48362a49969e7ac6014f63f39c76014f53dadd76015006894f66895006324946324ac6894f563248363249963246c63247863256d6325a46324746324806325936894e16894e962a15062a15963246f62a47663257b62a57b6324766324826325956321bd6321aa63214a6321576321bf6321506321596322c76014e16720486014e966e42766e4a36298b046692e66e47546692a66e42646692666e4a246692866e49143343562986b4669276298a26567956298be3f39f33f39c53eae5160191f641d326019266321ab63214b6298b36321a46321a36321936321926321326321316321416321406321a96298746321386298aa6321476298c961a2d961a2da61a2b66019165f159e5f15dc),
      (49, 0x4669be4669bb4669b84669b94332c142d92a42d9523f39f63eae526321a263219163213063213f6321a863213763214661a2d761a2b56a67ac4e2dd76a67ab6a67ad4cb9c769e8fd69e83f69e8ff69e8404cb9ce3f39ce6a684069e84269e84162a2c74da04862a14a62a15762a46c62a47462a5a462a56d62a47862a48062a59369e7af69e7aa69e7ab69e7ad62a1bd62a494)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x69ef6d72edd645eddc7031e07031e169efd18863ed6e678b8763f286b633851b846db46456b4736ca18d3ea1dc84dad484dacd84dad784dad67031d183caec83caed56b4773ea1e481cf0482ccb082ce8581cf6b7031cf82cd2181cf406db45a6ca17d6321a163219063212f63213e7f11de8011b77f11e061a2d87f15297da7417ea65a7ea66d7da73a7911c67c11947911cb7bb7557bb7567bb70f7bb7107bb71a7bb71b7bb7417bb7427030df7030e07bb6977bb6987bb6d37bb6d47aa5aa7913656db46256b4756ca18c3ea1df770ede788f64770f58770f1b7687a276885f768865770f1a768874740d87758d99740d91740d8e7385aa7385b27385b3740d8d7385b672eb15716cf5716cf3716cf47031d06fe8736e678a6db45b6ca17e),
      (12, 0x8a3eb38bb67e8bb6818a3ebf85187e89184a85188772eb1a45eb2148eccb48eccc69efe9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x92b087a68b6692905f928fb1a525a8a525a995b2b65b240495b35795b42ca02d0ea00edc97099c92ae9a92b158929097928ffb95b40292b05e92904e998823982a7295b37397099892aecb929009928fa0928f9395b2e295b2c892adf192add29d354195cef39457c29457c195b267a224b8a4bd9ca4bd9da3a204a224b995cf3d9454479d354295cf68945ea19bab5f945ea095b41ca04cc592ad49928f2c9709109d354592cc93a16d0aa04cae92ad89928f6f9f24b292ccfb9ee87a9d354692ce5d9c6eb99bab549a5c8892b10099882b99882a99882c982a7195b3aa97099992af2f929023964e489630da93256395cf54945e6390a6a99325d292ce4091684990a99a8f80688e07298e072e8d86258c85e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x928fa9a68a0eadb2e7acadf6928fb9ab202bab202ca68a1caa2dd5a68b89929065928fb7a5202da99f2ea89660a79f87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x95cf3bc4f3c2c0bedf95cf65c3f403bf42dfc2625995b41ac0bedb92cc8f19e7a2a04caa92ad80c1badc92ccf619d2fbc0bee092ce5819d31bbf42d919d32092b0f995afdd95b3a792af27bcbb8a95cf53be6a51bdc355bcbb8b02c56b02c56cbb3caaba0c43ba0c448d86248c85e3b92c44b92c4595b2b85b240295b35d95b42eb222c9b1a5b4b1a5c395b4036014ef95b2ee95b2e892ae07601924b82b97b82bcfb82b98b82b99b82c1db62858b82ba1b82b96b7228fb6285cb34257b34244b537c3b3427eb34245b4ac36b3424695b41fb22294b222aeb22293b2227cb2229db1a5afb1a5cbb1a5f4b1a5b1b1a5d7b1a5fab1a5e9b1a5eeb1a5c1b02153b02156b02155b021546014d16014cf6014d06014d2af078daf0792ae8af3ae8b19),
      (48, 0x95b2e592adf3ab25a2ab25a395afca95b380b1a5b895b2ca6014fe95afe695b3b3b1a5bf95b2d995b2ce92ade860192595b33295b2fd92ae5460191b95b2f292ae0a95b2b45b240395b35395b42aa02d0c92ae8892b14a95b40092b05595afc795b36e92aebc95b2e095b2c692adec92adc6c0bedd95cef1c5ed2ec65cb395b265c1bada95cdcfc5ed2db72332c1badd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xa68a0d95b2dbcb1bfea68a1acaa9a3c91635a68a11c8a857c713b1a68a1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0xd54dc7d18febd1ae7dd1b143d19087d00aabce2d0ace0edacd8b37cc87b7d54dc5d18fe3d1ae76d1b139d1907fd00a9dce2d09ce0ed9cd8b2fcc87abd54dc6d18ff0d1ae95d1b150d1908cd00a9ece2d08ce0ed8cd8b43cc87c8d54dbfd18fe6d1ae78d1b13cd19082d00a83ce2d03ce0ed2cd8b32cc87add54dc0d18ff3d1ae97d1b153d1908fd00a84d691ebce0ed1cd8b46cc87cad54dc1d18feed1ae7fd1b146d1908ad00a8ed4a453ce0ed3cd8b3acc87b9d3196dd18fecd32742d1b144d19088d00b25d009e7ce2cfdce0ec3cc8ab4cd8b38cc87b8d21a79d18fe4d22a74d1b13ad19080d009dace2cfcce0ec2cd8b30cc87acd21a78d18ff1d22a73d1b151d1908dd009dbcf1843ce0ec1cc8b01cd8b44cc87c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xf6d32af5749cf4532af36106f250c8f1c5a4f1c5a3f1c5a6f1c5a2f1c5a5f0980bf0980ce6c595ef673cd825fce6c594eec59fd825ffeb45a6eb45a3eb45a4eb45a7eb45a8ea9233ed1234ed1233d69212d69213ecc561eb45c4d825d8ea9228ea9229ea922ae9966ae81637e746f9e6c6e0e5c5c6e4129ae3d4bbe26fb2e1536fe037b7df9bb8de3ee5de3ee6de3ee7ddb544ddb548dc1de3dc1de4dc1de5db1b7adb1b7bda959ada959bd9b7b4d9b7c2d825b2d71bebd71becd71bed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 0, 3, 0, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2216
