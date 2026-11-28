module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2528

private def images : List Nat := [
  0x356e01224b2b5f134ae01228b2b5f104aa61220a7dda599011bd14c71848b8955818089308e13aa60120c9a6eb9a8557100cb20d0152e60118a7c669152c60118a7c669052e61224a8bda5a9011bc98a408ce34ea01220b2b6ef342a01224b2b6ef819881008e9d954819881008eacd56a094f91808b3090152e401a488bdab3398810090bd553332c81008e9d15134a84009105ddaf600d5b28448490f3398810090ad953728558100cb20d27190c20050bc954a204dbca0a200ceb285161014920ce731479da84009116285371016a20d033aca10090acd89a10099d9cc508d080055b48c46290f03a765118685523332c81008eacd5161a0a2004ebc91464e2022ac919df403aaa2326685d231214e30092bd1911224c30090bd14f011503090cb524f9b1c34d6c401a0b341ca10092bd5891299030088a59d312a8e300889599102a903090465a4f63a034d6c401a4b142e033aad2ad33132a023af13cd2bb894e30088951911220c200d2ad9cb0094e300889519113aa0332cb2a67114115718179288ca31478de440090f33a0a20056ac90d3410c20056ac94f1220c200d2bd5cb01190408caa59d3a31c34cec401a0b008d651188941d53224c20050bd14f14a0c200c8a5dcb1224e200caa5e0d91011bd18a408ce14a0c200c8a59cba284fbc90c200d010097a2146839939204dada0a200ce009166114684a8f3424a2004ebd10d142cc200c8955cb61a4a20050bd10fa9a0a2004ebc90d01a0a2004eac90d031478d2440090f0285161014920ce919d440810b308ab1a0a2004eac90db090e200caa4a0d8a85661014920ce031c34ce8401a0b15ea033a6d2ad3135660232cb1a62f04d2465a3558cef15e60232af3c52b15a60232af3c52b356e012a4d2be2934ae012a8d2be2949013bd1cc508d07895791808a309024ea0342e91adafb80944094683993980d7a28447410d15ea03426f2b569a0096409468399389013bd18a408ce7a04dbd24a200d00522455a686bce300915b30868494f71009ada0c508d2010099d1cc508d00094f91808a3090031479ba8400911100d7a29047424d9204dbd20a200ce011537184cb511001011ac98a408ce000d3a28447410d0204daca0a200ce0284fac90c200d000094409468399315660332cb2a62f1566033acd2ae29890179d14c71848a00d7928447410da8956818089308e2466033ac91aead9a8567100ca20d000917a30868494fbce2022a8919ded011979204aa38d0008d7a288883993b4e2022a8919dedace2022ac919ded011567184ca491004e2022a8919ded0309371856a29101390c30096ac15205091618579290e,
  0x61ac81008e9d15171a6b85aa02312333988100968d15271aca10090acd89010d3a284eb410d010d562850b490f40acd84a80229e740a8d84ae0229e761ac81008eacd51331ca20056ac11233988100969c55450a8e3008895991010d36284eb41140189440950b39931290e200d4bca0d5505161017920ce230099d9d4508d01214f91814b3090a31478da440090f4484dada0a200ce4504dbca0a200ce5504fbc90c200d01011771a045524db31c34ce8401a0b018958204eb3152201924094675a914484dbd20a200ce22811bd192408ce010d1a284cb391200895b38c89299171aab942e02312381aad44ae023963819ca10092bd589819ca10092ad98983a435de840190d732034d6c401a4b201d791a02532a9010d5b3a0c509129d62022ac919ded12a86011927de29b31478d2440090f3398810096acd5133288100968c94f34244009155ddaf33988100969d15112a4e30090bd1891299030092bd1c912ac6011947c669332c2011534c68fa285661012820ce61a040090e5d657142a4019d26dd6933288100969c54f342e4009155b64f34244009175b68f042ae3090a95da504a0e3090aa5da5ba04daca0a200ce05aa8119cc8cd6503ae811a0c9d5658094e30088a599303aa2342ec4cd65142a033acd2ae696090e200caa4a178a85361016a20ce35aa20118e5a67199009ad9cc508d04c2435bac401a8d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x1873c01873b01874300062f0006320005a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x20af3020b19020aec020af2020b13020b1802078e02078902078d020af7020b1f020792)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3146c23001a73001a93001a62f4be82f4be92f4beb2f4bec2f4bea211abe2f2a442f2a462f2a472f2a452864b124d3d427e0f22e68b12559a22d507f2d50012d507e2d50002d4ffe2119602caa102baa132baa152baa142ae2f424d3d927e0f329e2f8225b5b28637f24d3d827e0f426f6d02559a1211ac024d3d720b752236759225b5c211abf1fd0ce20b7511fd0cf1fd0d01e9afa0716e319d9901d6fa517182c1c049a1584071b846e1a8551120451189af90716e219d98f189afa17182b16013115840614813b13849c12045211095e11095d11096311096211096110454710454610454c10454b10454a0fca8c0ed34a0dd29c0cf5890b54b90a9aef092ac9089ad00716dd062af305301d04168a03026803026703026d03026c03026b),
      (83, 0x4aa64f48208047945b4be7d3451c794aa64c3d9aab47945a49e918451c7a46216a48208147945c46216c451c7b3bb01d3a26c344e8984336a2426ecc3e5c8d3ccd203cce833cb12d3d9aef4118d63d996840369e3fe5213e5c8a3d99673cce843cb12e3bb0323a26ce05303105302b05302d05302f05303005302c05302e39c3822f4bee2f4bed2f2a492f2a4a2f2a4838aa0d2e68b4314fd038aa0c2d4fff314fcf38aa0b2baa222baa2139c38329e2ff314fce38aa0f3268c0314fd120b70923675831505d38aa0e1fd0c431505e3782233684c83503d814813a13849b3503dc11096f11096e11096d343acf10454510454433a67f3268c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x5a88f9590f4c5bccba592d625a88f8590f4d5bccb9592d635a88fd590f4f5821c25821c555caf556dade55a7ad543d63576b223d996656dadd4118db543d623fe43a53420c53420e55a7af543d6553420a3150035238c050ca0b50ca0a51c39631500450ca0d31508150ca0c4abbe4480dc1020e1b4e83ab4abbe24f0dbb020e224e83aa4d0c6e3146e63146e746211b480dc84c8da13001a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5e995268e4b06650255ea6515c34335c34345c3eac66503d6d18566cb6754118d86cb0244118dd6be121679973679995679a773fe4b23fe4b33fe4c36a3463696292645fb0645fd54118dc5c1e556799725c1e575c1e585e994f68e4ae6650966799945c34075c34085c3e9d6650a81d723965f389604857604856646f356362fa5770fe6264a961735f576ddd3d99693fe4e34118da6048553fe43b3d996a3fe4e44118d93fe4ab3fe43c5f1bc45d2c495d2c425d2c415d2af75d2af65d2afc5d2c2e5d2c3c5d2afb5d2c2d5d2c3b5d2c485d2afa5d2c2c5d2c3a5c1e2d5c1e2e5c1e3d5c1e3e5c1e425e9a5f5d2c1a5d2c185ea9f45d2c005d2bfe5c3e5353422605303a053037053039053036053038534217534219534211534212534215),
      (96, 0x762f58101ed4101ed3101ed27f98537f98547e98987e98997e98975d1a925d1a915d1a9f5d1a9e5d1a9d826f4924d3cf27e0f68074c2225cf781661e24d3ce27e0f5807441225cfb5d2aff5d2afe5d2b045d2b035d2b02211abd7fa18b7ea1da7ea1db7ea1d9761b2a761b29761d96761d95761d947d13317d13307d16a07d169f7d169e74919f74919e7391d97391d87391d65d1a8f5d1a8e5d1a9a5d1a995d1a987cd0dc0ed34b7bd29e7af3d379555878aca377acb97631a37631a27631a17512de749e81739eb2739eb1739eaf7215cf7117ff7117fe7215ce72166b7118235f189b6e3eca5f21e06e421e6264aa6be12270e28970e21765f3876f74f365f38a65f38b6e347469628f645f42645f7b5c1e5e5c1e5f5c1e615c1e625c1e63),
      (96, 0x5821d35821d55821ce9315eb93166593162792464c9198fd88b24988b24a88b2488a995b902cd4902cd35d1d395d1d385d1d37582e3f582e42582e3d8f1eb48b1f1b7518d58b1f1a8e95ec8d98288c1ec98b1f138996c78996c8889da1889da2889da089935b89935c8a996b889b3c889b3b5d1a955d1a945d1aa45d1aa35d1aa2899470899475889c96889c9a889c9587ce2c58354f87ce2a87ce29582b1b87ce2b87ce2586c78e3146ee58354e8347396646fd85223b7e9ba77e9ba87e9ba65d1d175d1d155d1d145ea6be8468ee83504b5ea6bc8468ef8350b65ea6af582e43582e3e5ea6bf7eae4a7eae49761c36761c35761c347d13d87d13d77d13d673937e73937d73937b5d1d0f5d1d0d5d1d0c5ea9fc8468f88347365eaa00762f59),
      (60, 0x5e995394d14a66502666503e7118d05e99509cc9889cc9676650a97218b78f11da9a3ad19be7b49be7bd9a21dd645f5d5e995168e4af66502466503c9911a098a680679a753fe4c297218e645fc05e994e68e4ad6650956650a74be7b24be7bb4be7c196c54095d2c495e76a3d99593fe4dc3fe42c3d995a95d2c33fe42d5e9a6e94cdb5664715664729711a688f138d8daa09582e2d582e31582e35582e2c5e9a57582e30582e2b582b2146218746218a462184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4621f45822f4b9159c46216e46217446216d46217346217246211d46212346211c46212246212146217746217b46217a46212546212946212858215f5821e3b8c9cbb7d3dbb2e11ab1e7ceb654b74abbe3b553a1b44ff6b45006b09904b7d3daaf99f2aee4b9b654b8af99f1b553a2b45079b4508346210b46211146210a46211046210f46211546211946211858215cab464db364d4a7c5ffb2e126b1e7cbad2934b09906b09905a7c5fdaf99f3aee4baad2933ac2168462161462165462160462164462163a69275ab45e3aa49c9a7c601a69256a99915a8190ea7c600a69274092ada092ad9092ad8a5b451a5b44ca4eb14a4edd2a4eb13a4edd1a0348ca03456a03443a36b20a26b19a0343da16f449e6953a034539feccf9e69549d38ea),
      (63, 0xbb189aa5b44da5b44ea5b44fa5b450ba9236c2a15dc2a15ec2a15fc31855a5b449af99f0a5b44aa5b44bba9235c2a15ac2a15bc2a15cb911e4c111bbb364cfbfd3d6b2e0fab1e7d0b6599bc062f9bee120b2e119b1e7cfb65f164aa650bd338ebc2eea4abbe5b553b6b44ff7b45007bc28a7b09907bfd3d5af99f7aee4bbb6599cb09908bee11faf99f8aee4bcb65f17af99f5bd3344bc2e6eaf99f6b553b7b4507a5bd006bc2860bb1bba4621f14621eb4621f04621efba92994621f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2528
