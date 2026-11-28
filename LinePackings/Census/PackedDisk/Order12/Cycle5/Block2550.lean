module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2550

private def images : List Nat := [
  0x30053b388855191710099d98612a91610119d9461228f700978184c551129204f6d2c60115169a1240815b388a01a4c5091579637bc4ea951834b8801224401a0f6aeb6732a20114999e3613aa40198b9a63605a2c22a6f38d35a8916718109288c75a620118b49e347c8cb6d6c2012096c0cb9d6c2011c9b8915718109288c1290e30094b459364d2023ac71aeb033a0a10097aa59395da0342a558d2e940cb6d6c2011c9100d79208e651518091671812a288c8cd20232c71aeaea4520232c71ae6e65a66011d148d754095781812a308e951a0122c579e2a019d040813a308a121cc30095bc152951478d9881008e838cb9da82011898091771812a288c899ca20055bb51250090408d4659d330055730924595130056730924515130053b30904514fac2e01224569dea75a035cea0321a56009571856549100204fbd24c3416502055bca0c339656009671854549108008e408d2551968090a200d574d969090a200d77559168915818179288e88095718565490d88096718545490d5090c200d7855d3bd1834c66033965332c8100938bd548c9477dea0121a5652e20114989df212a4e300978a5943328810091bbd5212204019cdaae7603aa811a13595b713ac40198b9a634342e0122456be8a04ae61220f695759090a200d57599165a2022a833be4898916718158288ca8913718178288c33aca100959a59144ae012a8579e2c322440094dbbe91a0096718525410d90090408d4659cb8d9834cea0339651220c30095bbd52659c34cea03416580916718159288c70096818545490d85aa033a6558d2c819d240815b308a100d5820966494f100d6820946494f8d9e022a833b648100d79289075189009558190c95de585aa01224569dea84ae01228569dea051834c6603396500913718158288c042a01224569dea122460114d7c696122060114dbbe54331c8100959c556941477dea0121a5331c810093b455440955818179308e0114c30917855d3121cc30095b4152331c810097acd51649478d2e0121e5619ca20055bc112331c810095b4d513328810093bc54f41a1250815b388c619ca20055b411280915718179288c0090a200d574d91652c20114989df234a040090bbb68f332c8100959c54fa90119d9861214f342a40090bbb64f12a8e30092bc58912a4e30090bd189a204d9da060114f7891651014940cca091651012838cc65a620114989df45091661014940ce65dc34cea0341657891451017940cc7809792054530d0b809582052530ce8dde022a833b64885ea01224569dea5009792054638d05091461017940ce9009782054530ce9091451017838cc,
  0x114e408d4b459312215718179288c33aca20053ab510121ca200d59c59601190408d4b4dcb12216718159288c33ad040813a308a5100f8da861224d0114e408d7a45931220c200d7aadd3b45e022a833b64801156718549410d856e01224569dea0114e408d795191121ca200d3b4594121ca200d7acd91121ca200d5b4d910115682052a30ce0115782052a30ce0115682055930ce0115582057930ce1221251015b38cc30057a30904494f6cae01228579e2a0288fbd22664d23a99d040813b308ab19ca20053ab5101cd2ca59c55c0c003093b522853ce371013ab146122d16a04fbca86011518204dbca860114fa90119b146122cf99011b31461228fb10119b1461228f03ac811a0c9d565b204dac2460114f980977184c55110aa04dbc2460114fb00957184c54910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 6, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x925e2020e6c00089b022c8c020e6a000899022c8d020e6b00089a051542020e37022c64020e35049378020e36022c8e020e700008ed022c8f020e710008ef000af5018a86018a81018a82018a9b018a9c018aa20189d80189d90189de018a7c018a9a0189d7018a950189d0018b22080c35080c34000790080bf7080be3080be1080bf5080be2080bf6080bdf080bdd080bde080bf2080bf30006f60006e30006e10006f50006e20686e9078c54078c50068771051931018951038eb403acef01895a038eb704936b01892b038eaa00081300080a00080e022d26018afa018924020ef90187960008f00006f8000791000af6000b1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x80d000b1b018a7b018a990189d603ad1a018952038eec03ad1b01895b038eed1524b701892c038ee700081400080b00080f000b1d0a30860a105d0c0b610a30830a105a0c0b5e0a30840a105b0c0b5f0a305d0a104c0a305b0a10490b28430a104a0a30890a10620c0b8314ae000a10630c0b840a0fa70a0f910a0f9e0a0f8e0a0f9b0a0fa40a0f8f0a0f9c0a0fa50a0faf0a0fac0a0fad0a0fb40a0fb50a2df50a2dd10a2df00a2dcf0a2dee1328240b19dd12aa251193c510a2f010a2f110a2ef0f9ef20e13030d0c9b0d0c850d0c820d0c980d0c830d0c990d0c7f0d0c7c0d0c7d0d0c900d0c910c0a070c09800c097d0c0a020c097e0c0a030a31570a2e990a0ff90a10950a31550a2e980a0ff60a10920b26900b268b0a0ff70a1093),
      (8, 0x3ad01038ecf03ad06038ed61524b6038ebf000812000809)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 3, 0, 0, 6, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x37127e37127f37127d37127c23c59817a50e23c59731253a3247c417a50d3247c531253b3686a83686af3686a2353bd0353bce34a4ba353bcf34a1f6353bcd312552312551349fbb1dd36d10c81217a5121dd36e17a25e1dd36b312549312547179fdd3247cb3247ca17a5113247cd3322473247cc31254a312548179fdc3006923006932f06880512930512922e12aa2e12ab2e12a92d46531dd36a17a5101dd36c2c528f2b93882b93892a97332a97342a97352900ce2881772780eb1895b2179fc1268c4d2587582417e817a4d223c52d1c965022156e17a4d121e84418956c2005961f85921e1e0413172417a4e41dd29517a23d1dd2901c96481c9643179fcc1b1b921a137017a4e31967f017a23c1966e118954618953c179fcb160049),
      (84, 0x1c965b3714e63714e53714e44b12184b121737128337128237128149c5e749c5e849c5e949c5ea3125404a128349c6551c96401c96531895d54818f92a99e047c5e73be4b83125414612184545d518952118959937191a3714e7448f294308c2388daf4296363719193e9ec44115873e9ec54005ea4005e94005eb131b4a34a21e3f25f91c95f33e9ece05128d2e12a72e12a8353bd534a1f7353bd42e12a431255c3e9ebd1dd35117a25f1dd3521dd35317a2601dd35431226a3125573d9ed61319a417a2661dd1f81c963a3d9ed72b98ed2a99c62a99c73c62ea3322443be2e62a9b64312558391ecc1a18e33322453ae4cb189512391ecd388ddf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x3712874fc1b33341ae18a0234c0dfe5006501ca05018a00a4c0dfb388db24c0dae388db14c0da84e1f523714fb4e1f504e1f534d1f2e4d1f2f4d1f2d4e1f514d1f2c4005e44e1f5c4e1f594e1f5a4e1f5d4d1f334d1f354c0dde353bda4e1f574fc1b44e1f583341b14d1f321ca04b4e1f5b189fff4d1f344c0dcd4c0e10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x561fe2561fe3531fc92e160b5d9f815893c2561fe4531fca5c8d885105ff5b9e4f5614a435257a31258231200d5b9e505614a55766d63125783120065a9c375314183247c03125793120070515435614a02e16455997515614a15766de2b936e5314132a97212e160a31228e5893be1e1dff5614a65766911c964b4c20721b1b8f5314191967ef1895494c20744c0d9d5285f05285ef5285f45614bd5614be53147b35193d559b935493725314844c206b5285c24c0d9251060a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x70d1f91895106f9f5f6ecf5068a6016dd35d31253f6ecf515ea63119684831253d6ecf525ea6306b563931253e3686a73686ae3686a16dd36510c81068a6066dd36468a2fa6dd398312556312554311ff56c654510c8135ea6371967ed5ea3c01966d931254f31254c311ff26b563b10c80f5ea6366b563a5ea3bf6ad46f31255031254d311ff3690c06690c07690c0267c5fb66c5bf68a60467c5fa66c5be2d4f8d65e8635ea63464e7402c52940b284f0b28515ea63363be3863be3b62017b62017962017a268c4c2587532417e75ea61b60673e1c964f22156d5ea61a5fcf7218956a6185991f85901e1e031317255ea62660673f5ea3a91966e21c96471c96425ea0661b1b911a13715ea6255fcf8c5ea3a85fc65418954418953a5ea065),
      (76, 0x1c965a4a14e578e7431c95ff66c5d566c5d347c6556dd3af3125457264b879e0ee47c5ea78e73a3125434a12827753af1c963f1c96521895d40b19e076406547c5e871e0ee3125444612174545d318951f18959768a31f68a31e448f2a75093a739f0c749d23739f0a41158e739f0b131b4b68a35a1966bf1c95f2739f3866c5d468a2fd66c5d26dd3ad68a2ff6dd3ac31226f31255e739f047264b75ea3c31966a73c62e05ea3c61966b531226c31255a6f9f491319a55ea3f71966be1c96396f9f600b19df5ea3c263c06271e0bb5ea3c571e0bc31226d31255b6f9f481a18e45ea3f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x7a41b77a41b57a41b61ca04f18a0081ca05d1ca0341ca0521ca05b18a02d18a00e18a0251ca05918a01c1ca0367a41c17a41be1ca0547a41bf18a00f7a41c67a41bc7a41c37a41b97a41c47a41ba1ca04a1ca046189ffd189ff9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3122be31258c7264b61966a43c62df1966b23122b93125881319a21966b81c963c0b19de63c0537da6a58ac38d3122ba3125891a18e2893b2618951310c7bd6dd3fc31257f10c7bf1966d53125737da95b7b3e4e31257466c61a66c61865e8641966900b285063be311317221966dd1c96441a136f88175018953d68af2668aeb468aeb75eafb15eafb25eafb987aac487aac586a90a68ae855eafb085a90784a32e8313db1ca0388220fa8220fb1ca0568220f018a0108220f88220f98220ef1ca04781140273a08c31201a31201680209631201780208867cfd967d06568a87067cfd468ae8367d0617fe40a7ee4be5ea96664e7cd5eafaf64e77b0b26917d9a1a5ea9657643887c2f8b7b40723122aa3122a631228c31228631228d312287),
      (52, 0x7a41cc7a41c97a41ca8c8e9b8c8e8d8b8e391ca04d18a0006dd26a68a8726dd26931258131200c6c65445ea9691967ea3125763120046b56385ea9686b563731257731200567c6ca68a86e67c6c62d485b5ea96364e7540b284e5ea96263be2c3122a831228931228a1e1e015ea9276067521c964a3120aa1b1b905ea9265fc85a18954718a0a3131b451966bb1c95f566c63b66c6366dd4176dd416)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x5999ee5614b067c9995999ef5614b164e7dd91990053142590badf3122ac3122903122918f15488f15458f153b5106075614c15614c253148a8e1efa8e1ef78d9ef4510609)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 0, 6, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0xa7861fa78621a786229e0dac9e0db4a38db5a29ed9a69efda59ef1a4059b9905939806219705e09e0daaa38daca38dada29edea11ed9a092a698061f9705de9f85de9f85e09f85e19e0dad9e0db59e0db69d12a69c1ef19b93c89905a19a85a19a85939905949806229705e192072692072192072296873095873695873592069b92069892069992075192075292072492071e92071f94870e93871993871894867f93869093868f93873d9386c592074492074e92074f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 6, 7, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 7, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2550
