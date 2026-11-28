module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0563

private def images : List Nat := [
  0xc293a055a580819c04098454848010d074d8ba894021910ab9b2800c293aa55a58e30044a322a4cc500188854d8fa0044530ce4ceb00180223991526600185074cab4b0088366670d640246e9c175019a5544041490e336b11b28e4cc0659683649c9880cb282223124a721b5836ab999c34901278900512066529193d4021da810086132b19ad2f011029315579e224101283e8a3b448201528d187780881494fab4f1009c662091a2a537557133069202ae9ae2660d24051d35c4cc1a480742ab999834900202092341b45b80e9ae2660d24055d26c0483a880a3a4d8090751000749b0120ea20232abd4021da8146927a8043b5020426f500876a04e3526c0113150a27651c99808b1a46e9b23401147854480288e3324c70086a4142448ce009948a88999a02022af928ad3400263a6a226ac98086a3942440c083a42415b452a4020a08719b5638043560a1224241810936ab2bcce009958a8899b26021aae50910010c2732ab826736522a010ef40848201548cd877c2424014471994138064520c22a42700c8ac184548489414023e8c319d49b0044c542718026526a226131b92c8d00451e634add1a008c3d00c245d31a566141125008fa30c250088941c66d1c6a41802266a101823124a821f432002742ac22e533b22e4d40458cce855001364a20910938065d58412290700cb9b08a20812a3da83c4c040a50a95ab71a0eab0044cd42408c0951eb6962e01853a44ab4b1c030a1499569638c0132915113399802655ea2263211810ab52b2be46101157c5456cd8021a8e5091010144a22477b61571a006110254e501200a238cca090032a1271194a2a2f991834980020946741a8950c8009d09b08baa0c20524f8a8ada960d72e603246e60086a4142449a593e0ba80c9181c68088a9228c03004349ca12210751b2120ea201521200c240cea494020a08719b563a93500878a0526562a010ef40a4ca454021de8151928a8043bd021280444a0e336a0309047322a9d208a3e4251d84001823124a821f5140065228e23250118159352b2be08936a670d64038c0132b151133718026426a226b53004c9bd444c5cc010d582848941156ccce1ac80040d21114f4519211810a352b2bd10a3e4251d84022127d04a3b0800300434dca1220202092854ed5b9d53400c2204a9ba06901844095503251500877a04071a006110254c4081aa8915af502024014471992,
  0x41190c5560f9008232150ab9b28369251de0224624100c92a913bc48201527d2276d1b2828ef01123ab65051de0224624008683a8c5cdeda49478808918808248d06d56e0365051de022460208c882a8e6cc48201557ca27680881424aab4ef00806239105366021852741754b00430a0e9aea963cf1a31330116348e3363e80228f0919c040984550d00088e651499804c250ce4cd701010a91a056d5c021850639754cc041191282dcda19c01128c92931010c27326baa6224100e532b33c40440a548b5e7524748b1f2011471208062a3599de24100ca2a713be151200e3288c9890402a8f9c4ed01102951eb69e2022054545af3cc045324243eb030092540486d5c6349d060089aa84023994341724084041a12a95af5080e34e152ada810184a2a478bd06038938546b6a04051250a9ded438c01128c9a93099e2f626a022c605118e11a74822a38a58f9008a3d0714b1f20114748e6b74680230f11cd2c7d00451c48549802468e3090021a0eab17289e8f6266022c60300447326a4c0078bd899808b180714b1f20114733a504004da288890940819847544a44a00336ae200464408e5d66c0104a41a0d955c29220e01975611c030a548156964a067010261154019d0a91834cd55809007194464cce010524454daa0c202a8f9c4ad3380414112536a260086522b07c9e7a454d90048281c4628c2ac91032002241d362ea2800c442a8c7c80793d4d80048280c20290f9c4ad83aad9090751010749b4120ea2004a010d044dcda89003124a8b1f5822af9094761002700c48224a6d40e231461468894242401c65119510104a42476add0a99c0409845480e8364241d4400202401c651193]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22520 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22521 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22522 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22523 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22524 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22525 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22526 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22527 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22528 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22529 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 2, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22530 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22531 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 2, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22532 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 2, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22533 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22534 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22535 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22536 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22537 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22538 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x23c75391156f8871e8e4172af1f028902d8c2016c6140b630302831980009e07a2e603d172e1e8b978f45cc47a2e5a1f23ee0d2b66869572c7495961a56c210918d87c8fbc34ada21a56c80d2b5e869574034ab9213693809b4810e92b507495ac3a4ac51c9bd10d853a46c29dc3614f01a07078d03844681c20320e161807128c03898601c482f57f715b4558ada2b45acb621a56ca15b4560ada2b8521c221169000c40f7099a40022d2c41881ec0c40eb09523cc22d2c82282151141138848c8042463a1f23f10e909a0695b3834ad881a56b908b48086207bc3103ae1a55b50d2ae6069571422d2c61881ed0bbe55055240c26d38c15491f09b483845a5940c01180e05130609c002d84e016c2680b613505b08782d84d816c26609683203004481418b0063994000275),
      (64, 0x3091879115a6c88aa4a4455b839ad491b8a12ce059ce3a4adb37153212e0758db1d4c488afe3091881115a64d51320445523222adb1a23bbccf16565a8b0605b18882d8c3812d0b45227bb321a5f988ea2cc2462a5f2130222ad9975238cb5160e5854632b2f669558e80a44f201f23e9222b5891156f47495984456a60f91f51115ad888ad5a4455c11d256c0e92b1c5eafea5068ad27c7580b596c088ad5e4f8eaf26390a8a438409703d826696221c7a311e3a98911618488b1a0f91f59115acc88ad52438f48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22539 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x22ca20816c61a685ed3342f6a22ca2dca44f785227923f96c8961519016c3f28859002913c89de089ce91618488ae14391f09115a70e9161c4455b93a45869d22b94b515c60b631205b187825a170a44f7a8548f542a47ba1523cd0a91e88548f642a47c20e293c82cda88134bf409a5f02d8c30fe68967f306b04b42c9115a7488ad463a4ac83eabff9e996c4f4cb604456a43d32d99e996c8f21c2c7782151334b21d22c68e915fc748ae1222b529115a7ce91638748aff222add9d22c6c82e5600b630905b18582d8c100a0c6a000279)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22540 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22541 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x5590b2a9151a568b35ca72259522a36aca2bc93a91fa0b63064813bd29c8959629172b148b858a463ab89d9148a8d6a13798522a37a84de415646c8ab2166562a96a75233d5115dcab2163522a342a22ba14e44aea4546c51b3f2a5912c016c60a9027794c2a39a84de5c681c1a340e1e1807158c03880601c589b23734d90c2a7954b93a91a02b68cc4d90c126151c456d17c9644b9490df02409e3d247744921c034813c7250404524774694100f490e022409e151c2d2a8c1698)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22542 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (61, 0xca21756510bbb2885e19442ecca21794d90b932885ed9442f8ca217a6510b832885c99442e6ca21716510ba348ed8dae6bd8d40c5c691db93486fb9a2257ac821686510c0b20859d9c3046c6225d63112e32886159042cc290e1e6100e6b080731984314cc218c6610c5b2886099042c6c821656510c1b2886119042c8c6225763112b31889658c44b6c6225a63112c3080725840390c201ca620b03b08072d822d32c1169a4a0d51b045a617e2d2abd00fe5d05442e82a25701518b6002b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22543 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x740defba06ff1ceb66ee73b1e73ad9d39cec89ceb63ce75b224ea4893a16d65b85bf8e83b6c739d90ba0edadd0769adc2e081e8b998f45cc9ceb66ce73b1d73ad9cb9d6ce1ce7640e73b1f180714b9d6c75ceb642e75b2018070e275244c3103fe1168f46e16fdb70b81994439cca21cd631151b188a899443a0c622a06510e7b188a858c453edc2dfa4a0806b70b7e5b85bf0e40c60720630b903171c818bee40c5d72062f388307dc21512de48996f244d370b81db4151cd8093a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22544 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22545 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22546 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22547 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22548 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22549 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22550 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22551 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22552 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22553 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22554 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22555 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x91c747c3034164d06772586f58fc1cdc717db6471d21205db47e0305c040a55f80b4efc06617d8812be57fb1f27fcd1f87688e1f8fbc57bd1de07b91b087f8c043c4184a2c182114fe048876020645c5c3a2e2e1717170c8b8b8445c5c362e2e1515175e89ac44441692e1ed14b0c0d0408b4bd06207a03103aaf6536f08b4bdbd5276422d1f41881eb79303c845a5203103d30a678c7b29b6845a525ea778f0930aa08b4a1c18582e08bb47045da7822ed140c0435f80bfa031cd880814a3f0167dfc09c2fc065c1b0a7a8d853cc6c29ec3614ef180711bec409822d3c0f9605d7cb0463e503782aa7ec1169e17b29b8045a571ea93aef549d57aa9408d853ac22d1e41881ea79206b159959022d234f165710aa9fa845a74c22d2360600887781eeba81fcdd8097aea07f7),
      (50, 0xe6ca5873652e7aa4ec4fd9f6ce6bd52735eab381674424c2ba7b075f3a84013817da41179ea08bcf13067ca84962700cfcda08ca1904650b7caf7019e3661ea93a91f87bc91c74b4e21f0c067e6a6a87769b2f7a988f422685150623d09822f3b4c9383660cf8f2e63369694b0958ff20acbfa72a850431251a4a2366dea93acf552802b2f7598928ce511b2cf53bc62b1ff79597fd626b10f105a4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22556 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0xb525cbc24b136d0511b045a58822d2bd999ed4d0bdaa685ed845945b00d7de8d50755655f3d91c74ed8d693e471d39610d4bb086a61fcb3ea60c6892d2962822d2b1a19544c4946a6865537a9de2d7a1bd2bb06935a5885822f3dc1179e612589ef95ea2ab40e5d6537328d030146817fab40e653499569a4caf4d265639b8acd552e6082c71b5125cda992e3d4497329f05774d26de3f97e452e1016181a074681668e2fb748176d602052cfc05a8a4893bbe57f39f27f814681b78e1f9051a06da8a09054207e8a103f95081fba820493410248)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22557 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22558 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (75, 0x275455718c09b732959c62d8ae5138d718cb3f8138f7c59de9e42054324955f908151c792cfde4954af24aa38f25a1c792cf5e495431e4b418f262bc793156049c07165b318442f2c630265cca563125e5d84325bc632cf4406b5f0271f18b3bd4c49795df8b59b0d093b812702c2217a610c9870616b7101ad8c09c7cdf8b5dae652bb7c5242b809dddd91d4aec3d077b1bcfbc92ee5e4976ee832b173295cb6a3cf5b47aa2e02ccb7015f8bb23ed5d87b2ade29ad6f162bb78b37dbc50eee832b373294bb6a3d3dbc536eda3d58941012b80b335bc572128201d7015f9b6a3f85bc59fede2c956d1ee2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22559 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x36634afa6202dd310176c42b8f5428d5aa13ced71021eb06459a227b4d11474d50ab16a8544da22ad5a82038d3101569880af44420ba22106cf00d6e7806b34a1d47a22104d00a90e7806af3a14d79a12decc84cae6426e72c0058b80a8b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0563
