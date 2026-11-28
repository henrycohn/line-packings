module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2247

private def images : List Nat := [
  0x20547b64022a270100a8b282449e765a74100913bd48100c4bc90ea315104534011835cdc600082ac0cc9290f0100a8cd82451e7122543008f8d94c1228a300919d98e0118a309117da9212212300977d14c0118a309167d250820526d6e0229e703890408ccada4b9514c3c6c2011c9100c4a2150b399314910200d45ddcc008c861150bca8f0494c3c682011c902a4261015820ce020546c240229e7020526c2a0229e77890a91816ab0909aa82710176a0d049180acdd6508d09090a300948d98e491809d9d4508d07890a91814b309003889b32b058cf3b9a122004d7d10a03089a5a6e58cf1b0948200d46ca0e7a282bb64a200d09b236011477d10299140ab1d6408d08d9f4011476c90289140acd96408ce1100c8d94675533ac2f20090d3bd441100e532a685d33891409d994408ce050cfbc9a2444ab900c440950ab9967a2c26d24a200d01100e9a98685d351100c8aaa675d33a99d0200576c90a1100eb2986855331100cb2a6675531a5a2c121479b880800c4a204e9b15660086a284ebc11262a82810177a0d2942f5019cb1a584938d55c2e0231239a98271016a20d091a0e40817ab08a60948200d67d2508aa8261017920cebd56e34a034b08060086a284eb41129090a81814b308e0204f91a8a895b7838d35dea0231237298281016a20d23d98a8ce840090f03a155118919e768080a9190465a8f800c49204eb315489180a595371848a00869284cb3910991c0b31558184804a0d11a97595e8b80449b8c8a2991a8044b38c89299105e712328919dea05a712328919deab880871a045524d14256200cb4d5cc13a16200d54cd8a89140b5192408ce059d511a0b2b6486a282bca0a200ce041d711a4b2b6887080881a4455a8da1140b4592408ce92282bb60a200ce65a34011477c90270082bc0cca2912a5a6e129874c08030044ac1c8b299301850611c85d6d3b11409c594408ce61140acdd6408d085ab3019cb1a58430808bba045524d1180e9220465aab1100a7c90665a911100abc1066524f01140a4592408ce011409c594408ce00044a38c8929911290c300949d9d0ba2826ca0a200ceac2c66c90e2004a308087424455a8d028943090c7de5062a8271017920d0a22c26ca0a200ce1180e44a0465aab1180e442c46526b1100c9214675a91a11408d992408ce020526114685a8f1100a8224665a8f611409d9d4408d0008c8a308eb415210086a314eb41120114c92054b38d00090692890b3994100869290cb3a15922826de0a200ce0118a71854bc910011408d192408ce000869284ca3910022826ca0a200ce042866c90e2004a0080871a045524d,
  0xb522c121479b88022a20acd96408ce0118692856ab91022a60ab1d6408d084af5019cb1a5841008881a4a7d1b7011c662856ac11255a227d10c200d201a04409569b99412a88200d76ca0e5522261017920ce22a209d994408ce0118692854b3910459e26d24a200d01008a8190ca49f71008871a0aa49b700904b38d09299422a808d992408ce2004a71988952d1b40d35b6a023923b38d15d66023123a3136011c35ce06510148b2c2449e7610144bac254a27920546c2e0229e7b3234011477c902ac2f3019cb1a5845090c300949d9d0b556e34a034b080011c2a3156819124081271a04552ed118127da848256d030934baaab44e3030914d66ab3ce3020516d2ca99de56d2560090f3c5449b2d4100913bd489d58e1a6e401a0b6de501aea6011c9018525ba08a5da5018505baa895da5018505d5c895da51180c9d5c455a291180e5ca0465aa91180e5c2c4652691180cac1c455a691180c9bac4552298aa82bbd0c200d29aac27c50c200d46caf501a0b1a5c489140b4d94408ce4da34011877c9426caf40090f3c5448aac27d10c200d295e0e1aea601189bc9b40090f3c544838d61aea02326963936012035d646048cb7121468d37940d55b6e0239231d5d05a6e401a4d03ab35118919e36a900c4c1c255a678d14c3cec2011c9ba0546c240229e7aa0526c2e0229e71d9d05a6a401a4d05a715118919df498082bc0cca290f9900a8d982451e712ad5300919a58e052ed3091179572aa0526de00229e71d18e4cec401a0b9b136011c35d6067d1b701a4b1a6048cd36011835d5c6ab276100913bd48bbaac100933c548b9a0e408159b08a0284f9da8869627428567ca80232276a242ade0a200ce7aa82bc90c200d0a4536011835cdc661140b4dd4408d0610104d5c695d63011cc409533c6d412292200cd5de0e01a125090d2be9612acc300934d5d06cae67d1102004aa2a4261017820ce33276100917d148619d020055bc90a951b60090f3c5447100a9d58245a2733ab0200576c90a6a0547de4022a276100a8da82449e76a0567ca8022a276a0547cae022a2714af0200cb4d5cc03ab7408cb2b61203af0408cb2b65413ab6200d34c58a142ee200d54cd8a149b601a0b4d5c41ddcc9a6a6011516c2e6a490e2004a03ab711a0b2b6489900a8b2c2451e780082bc8cca290fa2ac27c50c200d2008c8611527d2d195db501a0b1a5c4100c4b2150ab99364d36011c35d6061228a818179b08e0118a818567d1126100e4cea685d6310086a224cbba0b6100a8cec2451e702242ab60a200ce03134011c35ce06011409b1d4408d002a827c50c200d202a42710156a0d0,
  0xab8048185662912754048185662912b4c047185462910acc04718566291004c047185462910142a8300977c94c55a627c50c200d4bc0d35b6a02392300904819d69a99500904819d4b299344a82bb60a200ce73136012035d64622ac09b1d4408d01008881a4a7da8d22ac09c594408ce22a80b4592408ce00904b38d2a2991452c26ca0a200cea494c3c6c2011c91008871a0ab524d22a20b4d94408ce451e2bb64a200d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 1, 0, 0, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (84, 0x178a058c444d06019d82f148f178a168bab1bc5b51302cb949159c1c0a6bbf454285229a8ca141eeb8a0f760507b7029a8c9121d618a0f5904467f423178b111f4609d93544de6de25be93121d63090eb2048834a202f0a118bc5088fa2c428f4e2147a810146c07e99b83f4ce01fa0c10f067a07835543c19ec1e0d560e84690742ba43801f01b01260d407c0543d940d50d419dc9e078a20854c3b43150c613aaad0aa72805da1382c6694154cef0a2a1604eaab0256a0411a44d078a0803c52481e2864104cbe078a4c03c51081d5a860e8f6307479083425001839400b930905748b0266c0010264407c94803573d8145a3808020a0400fe01c1b100a09500209aa000254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x141eef0a0f6fc9d879a4ec3ea2761d39352ee4759b964ce8f91c6e7f89bcde096c1602148de10a46e085236494a21e4a510c2528850ed27ec759c4e3acdc821f4648eb37bc87a77038dd0c216cdb927da5081eca83f60e10a29380eb3898759bda43d3a3216a63927da4c90a98a473de52339e41151b148a8dd43b49f91d66e510fa2f085b36a4472d70a29360ed27e8759c503acdc921f45e8eb37c087a75638dd0b216cdb105d34c81ecaa3f60e00a29358ed1bc4759bf839c5cc1c6e888fbabf45670743b46ef1d66fd8e7172471ba1e3d61ba159c270ed1bc0759bf239c5cb1c6e880f1bee05670a43b46f21d66fb0e7172871ba1c37dff7159c3a8da5e746d2f3636979c1b4bcf8d652086b29003594811b4bcf0d651fc6858da342c6c1a16358ccb1dc6658ec32291b),
      (1, 0x283e21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (54, 0xbc7d3c5e3ead2f1f539a78640c2dbe6685ea825263f12931f09498f25c18322e0c1699d8ae099d04a5993362ccb5319b38d4cac55043d36232707018dd34caaba1662c39f30b6f41153fc0a355346068e922a7f197ed628bc812c5236822e9f9194d1440a46d065d3f222821a293c9a50b834f85c1a7a2d8f19168d478b326685996a42c21c395c715c87a6c254b84e2b30dd155743ca970c0534511291b46146aa64a086ae4f26b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4857818a6bc105427d229a8d345692da2b493515a4a029a8d2456923a2d11a44467d0231766111f3ba3dc3091de71e8b5db7111f33a3777a51688d42233e7118bb2888f9d918ac688c5635462b1b088f99918ac668b446b456a008a6bc0d109cec8ad403435c1722771f9106244884e7843b45d21ae0bd0b518685a8a442d473a16a3c90b51d684820b41c1f22000f8d04064881854f4001f21fc0c8cfe06487e820b3e16709f03a64f859c47c0e9a3e937f9f03a583801dc7b83650d80921e812e436024679825a3c467f1d84548efa39a7639a93ac4889d03d28e627aa7313d403577683c4fdc0d515672bebb38b3aa9c172080d51546ece5237587781aba001e27ec06a869379b4010320f881908006a86820641f9bac3c00504b46d04b93601b29ac048cd602486a00ee),
      (96, 0x456a0e22b507d5475c48ad418456a0d088912c44773ea973b943b45c8889124447738a973b843b45c088ee6550beee8768b70611a6030ec614ebee4a75a57061d89a91cedca98712a6df7743b45b0515060187602a5df722a61c5291cee10ed04414541c23a04aa91cee5468c72a217154e91a626c91213648929ca2094d119128665893648969a23383e8cb1088ee7941812a85a69a111224088ee6d3f871485a69c111dcc27f0e250b4d329e97154e9d80274ec0539498e9d3b124e9d89a6cee613677329ca4c94d1d71030ec013a76309b3b9b4d9dce27293293475ec9b3b9e4d9dcfa68ec285e27aa9951cd1789ea25ee6a5311e949791524b0488a5433f85b5186945c7e0a2a008b6a3ad27705e93b82e16d479249a2e828a8062da8e748e73c24739d85b514891b122),
      (25, 0xada4c752ed2b8b69a7124d1708767140a2a0f8b69a6924d172a3464156d104ab6932924d04492671456d264a49a2d85b4d329268b75674c38515069544670aa3b0a55e31caaf1905544644aa3af6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4569368e35d8d8dc1624b60af1d6425a3dccd471aecac5786f25b0588eb212989aed2c4d764626bb2b135d8c759092c073361c6bb4b01ccd428a4da40c848206424903212881909640c84c216b1b30d76dc28a4a0c3446b61a23530d11a485ac66c25de90a292390b58d583e71e14524d4d99f3a6ccfa1215e089b3e664d9f33a42a349367cec9b3e7748546990b58d180e18414525b5f8bb2afc5d997c27d23ac8405eae412f0c3c17861de3ac83f5e27290eb20f976ceaabaae805d5776aeaa1a1755154baa8695d5455ae6da01707d76b713f65b89fbad83a596c1d34b60e9950d37fad8b3896c59c238d9675aef549a1512871b2d2aff127342a280e365a168c2d868544d1d649f2cf3fc875927aaff11a5915142c50e75607b24aff11b22a36e9469fa15cc5744546d7),
      (1, 0x3ac84c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x16ba89ab5d4505aea251a785b0c2e24e685ea9626cb431365a589b2ceb3c6d759e36e99d8ae8c2e236b227e8645ec918b0e74c2e234454ff228d51410324f481927cb5dea65aef551a17a94d3c2dcc7f875342f551a785bd68c2dc685ea659e7f42cf3fcccec6448f730f591536ac50f60c587b0c0730f22a7f9946a9b55cc644454fe8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x59e4df16c78d1bda3b45b1e3365dec719b38c0ae38b043d35c2a5c3ab7f7fdcaaba1c54b8966f68ed91541dca35508ded1ce22a837ad75f216baf9868544b1c6daf375dda8d0a8a2ce55bc672add9a151396791bc3acbb96e5f10acf26c96793783acb9726746db6c9bdd977af24546f61d65e18eb2ec087a72e42d4c56d3b49921531d607ba6d9f2ed22a36f1469ff8c0d1ce4546d86c087636043b5ae1c82d491316a489934e3a2da519b4d28cdf68c4433583d9dac1ed0d60f246b0792b56250dab1298d491356a489b34e3a55a519ead28cf768c46a17ed62da1db3c685e642e9f93b3fd274d0bccc5d3f26672baeb395d719a3834cc63722d8f1b133a090b63c6acbbd8f33671895c716487a6bc54b8526577dc1557440a970c4c9ee0922a83c146aa14c0d1c8455070),
      (37, 0xb5d7c95aebe6ad75f18d3c326e0f851342f55b3957019cab7ece55be59e4d9acf26f4cec63e4ce8266d93a032ef630cd9c6465630d21e9b19938385b4ed28555d0c3161eeb67cbbc8a9fe851aa863034729153fa4bf6b7aded1bf6f68e0174fc95bda3b8ded1dd2e9f9237b473dbda3a0cd1c19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 1, 0, 0, 4, 0, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x795be140d9cf2197720f41beb75e2ca3caded1d78b2b0cbb91830acd4185489fb8b870ba566857056420df020e30170717c67ee2e2424ee41d1ce790837c2838c0541c5f15d34bb0e9a5fb74d2fe3a696ca0c2bad0595d982caed3b859a9dc2c5ef3c5ba8254cf40d9d1204533cee1669738a6539c532dce2998e714cd738a674046de5cc783900b5437fe292be8d50dfc3bc4fdc5a77e1f7238d8419f46a88fe1de17ee2d43f0fb8df6a190fa35487a0ddc3e74dbde56f6ef8efb27baa5dbcaded9eca736f5507b7aa8423d06fa9e78b40f2b7c071b0563c09599e837d2f3c5a1795bd93c59cede04bb6ef9226770b343b858b9db2cd0ead3457173dbbb34ca5c5cf6aebc5967568f53a39cddd34a12e8e741738a32398f06dc6c20ee5485272757638d82b5c5cf6ce12e7b),
      (17, 0x1011b7a7ee2d1402d51215c20d0dbee47f0ef23f7168df87dcd0ff49c86df733f8778dfb8b48fc3ee5876995436fb9de837d8f3c59f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 0, 4, 0, 6, 4, 1] 9 78 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x1108c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x8a06a7c482c8e281aa3130ac58a8629c4c2b5a2615b1130ac38a0628c481dc2240f2913076d8983b3c4c1db2240f2f11005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 4, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2247
