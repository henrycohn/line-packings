module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0642

private def images : List Nat := [
  0x93d420119149c045426f38d2c1100684dab4b80a2325148cef01006745634b00f508046452782880121d369c0a20048745a712880332698bc6f4c66c3008a83d020119251e20232691adc63204022a2f934c40090e9b60a138c0232299ac0233a6b2b608130c022a4f8a40f4080464547130c022a137a4103090d93cab31002549af8a4c400952835e9020468366b2bd5193040338897080464d278a8c4009126be2a138803424d5a586011d348d7032040229938bd840091193cea1008c7ce29598040090f834ea0204684d656bdb192840338890288c9c5233bcc0121b27c544011527c4e34b0c0129b37c5240004a6c5e7490116a8403388912880331c99c44c200ce82e6931002441af929820115289de883e4a100cc224c4009107364a100ce5cd31610040091069dea100cd5cd31710040095069de9138c0231519a40f8284033089138c0231528a4c2011528bda8118046464f4adb2820403388a041c8100cc2280233a33595a81008c945e95980464e2f48cea1100674d698b0c2011527b6089be08100cc229d2820403308a9c1c8100cc2284032e714bd8430048849af51046011927a62b00804541e76a04c3008a43e33130c0229127c4536180453d31149860114f4c44c200ce9ad3112880332514bc4c200ce82d3312880331d34c66022a2f3b50264544008d243cc400912835ea138c0231514cc44019d19ad2c81002449a77aa2022a4f3b5028980464d235b8d2508046452f98048741a7511c01221269d44341020118f54a0012a4f69d2432040229917c8ce408046495013080339105cd92510023410f93d44008d043650510023390d7c944008d043670510023390d6c648100ce22a6f510023410d8c944008ce43406122136956e03d44008d043410510023390d14144019c96484a200cc8a5f212880331c98ca0f920403308a0204674d656c044019928a5ea110066452f92840332514bd447410201187549c24424a3b080130c0229e98c8536180443d51100cc9c52f511f2820403308a03e08100cc22846011527a62c130c02290f94451618044494f149860111053c4c3008a4424f60d2f9400451d834ba500114714544019d3625e022a121a586,
  0x53710068356914584019d35a408119d36456511006649cb8a5127a8403408c99006745634b0d1610024494f4808c9c4ef50a040090f9b4ea33080129127c4ca20048935f191804645235ba220115279da868048849e7510ca2004884daf349020119153cd0408046494f6204022a277c8ca200488364f14dc6011516245171804549896804a945e74900d408d074d651308033a135a511928403388c8100674d634b240232291adc6140c023a695b58023a691ae0632840232698bd00129f289d84310024426d7a84e3008c9452b3308012a4f8a413611c982c673204022a717b4c81008a945ed3080464d317aa081008a93ced0008c8a46b718060119148d6e0204022a0f3b40c22a5138d2e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 7, 4, 0, 4, 5, 5, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 7, 4, 0, 4, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 5, 5, 4, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 1, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 4, 5, 5, 4, 1] 4 12 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 4, 5, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 5, 5, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x1046c0e00481c00f0080640100c00a07600808d0082240104700201880402f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 5, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 5, 5, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 5, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 0, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x5c0890b00a81601962c0340540df8a81d31503be2824204e2840900a31101a42002543c3e18747c30d812a1103483212a8580d90a11cc12c6902204d83c1df0681c60d0390160518240d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x3208183402d06805c0b00701601182c022140d0c3f19a88633490461f208c6c3f19e07e33b8f46341d0f2e3919f06e3208580d60a0d0812c574682800cf15919e2b431c530638a90c7151)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 0, 0, 5, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x160a062c140a4e1fc49c3f91387f3388c5a7117ece22fe1bc5f43609e26a01dcb65dc990c743218de687558a244a190c723218d8684538a24379a05953303684a3e34c863718d1cc31a38e6347349481f94489322a000612a54be82b97d058229ffc4a3b0cb874e160b992d954a582de4b05be914b992710d84e21b49c43714486d2890d8582ddcb05bd95da402a2de253217ca243013886026ade2452dec8a5be928aa52410be4669008a5bb914b79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 0, 5, 5, 5, 4, 1] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x3a86e0730aa01604f82c09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 0, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0x1d26f43a4ded209718e93792e1c3c39302872605a5064f1b935e3726c1263fc0e937d1c981c3a4df8726082412e51b93643a4df072607a412e41b9362281a3828346a0868c3f0d04411b087e3870fc70d1e8d803a1e64723890dc6cc3e0790141a28258af0d04ec0962be12c5811d8ae0c716d18e2d88d25007e5b80fcb6f458f643726b1104550c71bc18e3762823890c26a89001c420c64791f7d082ff8a08e34111b42823910446da008603f10be7c0f10f635e04b1a03c876412c684258d11db14c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 0, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 0, 5, 5, 5, 4, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x3091c8bc61bd78c382f180a65588ebc61b5935c52f186e541fd2a83fa18ca5a184cfa1394ee943f8c68535a34e9b4692c4c53b956e5e7b0c84d5e2dbaba30c9284f42885495ca8de98ca4c68280a632944c652a76c6f161951b071a35f96a4941e3c68523250751469294b72f3978b70ae8c334a0dde9e1799723d52632961a09da98ca5d3194c1db16d58654ab0ca911a4a4adcbb25aadc68822a567951ac32dc57068aae0dad5c1b82ace7c138a1224027d0c71da184d61200468418f8f23f0a106055599eeac778d4cb9fa99740563bd2a65d054cba12ad2e55416faa82ded4cb78a94860510a988425fd438d70440914f0bc8841b2d3b9539e43b44d8b029b1609362caa632b74c657076c5492e277a5c4f1),
      (42, 0xd0f789a1ef954170a684818d09072a0fec669e6abc61a578c33af186a5e30d0cd4fb5505c22f1805309278d850e5b0a1db6143a66abd0613a29aebd4b5d8396aae06d3514cb8710ae90aa5e310a94199578c09af1814498ff8cd3b69a170daf18735e30e2cea8e578c3a2f187266a6fca82df9505be2f180b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 4, 0, 0, 5, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (50, 0x1dc143bb82b4770550ab24d15674389c50e12013cd75c790c71ea184d81200448418e5da4493a88f23c8fc4841809cc4ffab1a8874bd82e36a9d58d4633aa3b71b482e626c9505bcaa0b7771b480e5217c44064a885384212f6ab25edc629c0440c9510a648425dd438d90440937089e6841b193b9541e43b56f8362df06c9be0da3731a86e635276c545b603b36c077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 0, 5, 5, 5, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x669e872170ee3b298b3aa3d8fd7570e4255505c146abaa8b925d1540862a8114550248a9d69173a01aebd7b5d83c6aae0ad35148b87103a88f07511e2941981d44773a88ef498ff70e3149d2f61ba5ec28ec5f113a77d9d51e46aa21871820a82de9505bc4668d48b91b7156fde2adfc455bfa74bd94e97b26275c1442a75541fcea83f9a1c574c309f71394f2943f66025edc2aba81a14e08d3a791a4b34208b4841166c32131f55b5be0bd14a13c6a214bd28a363db30f1a0a0707cd0e0b9899db1bb59e5b902c65d7e5a9a507878097aafe5cd86852425074c469296fd2645f5590be0bd24a0dd4e113d1283d3bdb3051a09dcf4cad1e995a9db16c59e548f4cad9d44703cc8777511bef321d9b98d1bc7197),
      (6, 0x242e1e1b1c555417066c4204d88442a0feb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 5, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 4, 0, 0, 5, 5, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0x9917f6e9747282649d04c9d5417372270b8b6551c89a8d74ba433634aa6c695cd8d2c74ba3e545de27ed099517799e13633b4b926c67d4e49f7979e312d386a5a70dcb4e1e969c432d38826c7454d0e809917f0e9746e62548cc4aa098954b2f3eb65a74c4b4e99969d385b2ee24939d49273b924e78a82e6a44e0e96ca1f924e83249d09507ffcad80a9337f52950ea4c81216cbb79252e0ac708d58e14aa0b999136a2ac4191588352a0ffe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 0, 5, 5, 5, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x31a39e634741505cc11500130921c3a4dfcc68e518d1cb229ffe634714c68e3114ffd229fd0453fa58c886984d2c229fcc453f9c8a7f6114feb14121a2823a8504848a090a1412162824305048720086c4010da8021b8504878a09104010df511cb69c2fa489c292d9541226a3244ef4914b9a9b12173624326c4872a100122973146a8eca8ba095da412a2e853c26ca76972cd88e495b016452df08a5bf114b9b9a11b74ca3508a5bc114b7a97b5bc545bf0a8b7eced2e32a2e06545c1694cfb5299f5a4d1df46a89caed2215da439e13613c26be56c0a4ad813a291df4523b88a5c2914b839b12792b60148a5c24d092ea1d754452e0a44db096ca9f2d953c8022526c5494d8a939b152aa8400100449a947f3),
      (13, 0x551286a90ff3521feaa43fc5487fca90ff7323004b6551334eef1d2700634720c68e718d1c9)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0642
