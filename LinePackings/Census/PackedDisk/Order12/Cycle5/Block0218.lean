module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0218

private def images : List Nat := [
  0x40a4a010d5bb9b020152120d5b3a2c2018e340579228a12ac8018959ba2c0114c11915bc1f26100eb4d478d1025090c010d5bc1f250094120cdbc26e0184483a4b6de88700963404d9228a0090a010d3ab9b000092120cbaba2c0100e64d478d102952e6101117b4ab10088848cbabacc0118e11915bca2a50a8c010d3bc1e84da63aadc6011919da23aa5860114f0094c010d3ac1e8aa663badc60119191a0800895bb16eacd27b4582011cb0104e659478d2485098801897ac26e0104c758cbac248201861214f8d2760090433a0b6d6f22018650acf8cd35000ce01051929a82300ab51c34ce0610106231517d2f22018e11915bca2a30050239899da8a71010655479d902100d02214fbd26c300901214fbd26c0100a732034d64601a0800893ab16e0091001893a31ea0008e1190daca2a100ca231c99dab0100c8229919daae10088341cb9da8c00046239898d24a10090339899da8a0100a651c34ce069dd23aadc60119150054231c99da060388281acb4d66c0004a231c99d2060104c33a0bada48001239adc60119101046531117d2f200048010d19b16e51012120d5b3a2cbbea79c5a0121650184c22917ac26e0100a120d59ba2c3004e941056d2ca15948018959ba2c1215201895b3a2c0288c11915bc1f270086b41834ce8a11808550919b2ce018542290dbc26e0184c2290fbcab03004e859056ca8a1100a448cdac2ce100ca922056deae9a6a7b4582011cb9c6c3aa5860114f01012120cbaba2c100ca44a056d6ce51014120cdbc26e0204a010d3ab9b010090449477d2cc0100a120cdac26e100c8849c55d6cc2018271acb4ce34010cc1290fbcab0201ca30a0dbd5339d623ba5860114f0104c3390bac2f20004a010c99b9b00104e531078d2f212808650879bad0008865218f8d2762014e1190dbca3410146239898d2f2008864414d7caf40104c551077cad01200a950c56c2ce2014c11915bc1f20104a650c99bad04d663badc6011910118650acf8cd359de23aa5860114f3008e1214dbca3400948018959ba2c0008c1190bac1f23004e231498d2f2011c262ac74ceb0100c82298f8d276100883398b8d2f204d27a4582011cb011c6509919d5379d527b4582011cb018448390b6caf42018a120d7ac26e01a041290f6d2f2000078bd420118900000612271a56e000034adc6011913080e231498d2f21180e2214dbca340100c1190bac1f2008c4732c95ceb00104c42a477deb0001279c582011cb002239a5860114f0104a331c99dab000002229874c66e3004e4424b2b6f4000825224d3be34008c462a8f4c6762014261a934c5f700000309cd2ad31,
  0x84ac6101147b4ab0100c951433be081225001895b31ea008ce231498d2f245246101568bcad1291201897aba2c14900512913bdb785a42301d54acad800d2758834b28a038823220d5d67614248010d7ab16e0508261acb4c5f2801d6348456a28a2598050a8f3c533038c2229914ceb60088e3410b6caf494282301d74acad2380a65a671a6b004a06101147b4ab201825228f3c67600040512493bdb0000714cd60339a5000e98cde0129a52280ca5a433be0840a5001895b31ea0114261a934c5f79a471ad960339a502471acd60339a5044e9acde0129a500910018959b1ea100ca231d14ceb6011825228f3c676008c442a0f6d6766100e55a833c64800904331d15ceb6000c22298f4c6740100c552433be081490081aeb2b5f41514041a4d2be3655040612c93c5f20308271acb4ce3450054231c74cef010112341c55d6cc040c0712a91adb20088c33a095d6f20008261a8b4c5f22300a75a671a6b0010c262a8f4c6762300e55a833c64801882722cd5ce342018e1190bbca34100c442a0f6d67610104331d15ceb60088643a0b6d6f28de67a3d420118910088339938da8a2004a331d3ada086284e010d5bca284cea7b4582011cb200cc1290fbcab001186742c34ce8a7101653051a22468cec3aa5860114f8de839a5860114f610165504f9220601182a2ac74c66e1008871a8b9de2c1009061a899ddea818121214fbd1848cee3aa5860114f40812341cbad98420054331cb9da082004c33a0bada48b4ea78bd42011891180e8550dbc944ac667b3d420118900906231517d2f28cea7b3d4201189b4667a3d42011890118a120d7ac26e04ea78bd4201189bc667a3d4201189008c8229919daaea5e2793d4201189008ce22155bca2c02892120d5b3a2c0308e340579228aaa667b4582011cba46e39a5860114f60086b3a834c64a60086742c34ce8a008d2229898daae0114e1190dbca347100c854cbbc9026101674ccbac10214a08010d5bb16e4cec3aadc6011910284c010d3ac1e8046839a5860114f00086741834ce8a04a86101117b4ab30808849cbad9843081274189ad9440308e11915bca2a018542314fbca083004c75a055d6480184e23151bd2481101242a0dad9c60205222991bd1c61100a44a0dad9c61008862a878de6e0118271acb4ce3410090522877de6c9c6e3aa5860114f02667a4582011cb046a39a5860114f0008663a834c64a01048551919d9c68da67a3d42011890008a120d59ba2c04e27a3d42011899de27a3d420118904667a3d42011890008c11913ac1ea00046231517d248bce27a3d420118900048229919d1c60022793d4201189,
  0x858c0712a91adb2a2246101568bcad9c4e9adde0129a5a4902302175b4af2020e53053b2286201cc55851a2246201965504f9220695206101167b4ab2280eb32833c648010c262ad14ceae302121214fbd18410112341cbad9842280e65a833c64801046742cb4ce8c1014834a0dad9c4b5602301d34acad2019674ccbac102b4a06101147b4ab010ce65a834c64a01152120d7aba2c0118e340579228a95e06101147b4ab6ac69bd5e034a258008e95ccb6d10270096854cb6c902059822214f3c674a100c959433be08aac69bcda0341e5bac69acda0341e5008ce231538da8800914229919d9c60090a231d3ada061214091aed2be344ac73bd5a0341e501844732c95ceb002c69acda0341e5752c6008938a92c5100ca5a433be081228a010d3bb9b0a4840512c93bdb0201d664d478d102011d03484da22ca12a8c010d3bc1e8848c0712e91adb49b2f589d4f408043424800897ab16e008d0239899da8a85e42301d54acad20154659c34ce0600954231c99da0670216231479d1020088e3424b6de8820152120d7aba2c40a4a010d7ab9b040a8a010d3bb9b020154120cdbc26eb4242301d54acad010d0759834ce8a12a88018979ba2c008cc229117d2f2100d24508f8aacc100c8550919b2ce1224a010d7ab9b01214091a8d2be3681a4e01055b29a812240512913bdb701844732095d6f24ac73ad9a0341e514a004128f3b5779c4e9bd5e0129a550096120cf6cab00100e651433c648024719d160339a5044e99d5e0129a50008a120cf6cab06100ea59433c648]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x4bc0001c02f00a173c021586011685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0x3449c8190bf80b81050546ce0246cb80d2d52090c4f04001c81e00900d15b005802b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x41e2281ff1120ef88b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x54805629f20b14725609ef4c4452de622970c13d87309066384cc8022598e0120ccd08d00b0451640228b1010ccb708665d041dfa41fce120f5b4c877176c3808221b80810d22fa067910831249c1712370b027f85773f82418b2146cf2090d9c84f4f8024367c1153e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0xc1331c5e8dfc2e4e3616dd180b31af857005e2b8026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x4808c92405719202c108f41fc4605d022802f91300f486aab4396eda212d59106273071608e3cbbfe20321c8ff4f707a13d03e05fa1e86fb0f2effc76a0b63a5ad21c58230d4c7ac6a62203530e41aa74a8e5b2a86a9cd638b69f1c58240e2c12469016437007f1887c10d534cc6ca720354d081a414e0ce3144640788310e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x114b4308a2b10941a9e498000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xc3997c229432114a49180643cbf5a2a5e64182eb33b9572c383f9bd01eb69d0f5b4d97226e4b7c7605be8c80f5b4e16a1194b309c458023a2bc14c15ba47433c88055a7cd2a25599509d0ca3078453048c2905921460f10a1d1381eb0430f582213f94849cb9141eb69e26c24d8c132f05e94362e4e2f16dd191332c48970074078028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x6bf04c3579e71a5bff44f7b6a2296b8114b6489ec7b4d0c9e0266404300cb819791b8cec288228af811457519b9394cba15420efd30fe70707ada68b7a76a1c04122bc05615b902033c88a559993325df785814342bb9fa120c5a0a36808486ce841d986121b3f08a9f20c13308c79c742e4e3316dd188bd8eecc40068078027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x3847729bf4cccdb60a06db04f3777661397234db6d446c84c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x3fc7c39fe3d70fc12327e09c030e6641feb6a8ff5adc61cced3f0a449f73718f49b007c555d3dc48f1ee2360f49b20146f903d26ca9e93700f49b8c79dac53cecd49b6c144f07b66783d5f36db521db34bcbabac86db6a33bed699db34b822aa1c75823e3a00819cc0f30e471d0711a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x7f8f5b3f04589feb5b4fc28188a9a78449a8c1ee22d1126a2e8800da38477020899350e04462296aa11456c848316024367a800022114a0821899250a05e68480d341809e2089929030274800021)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (68, 0x550b58aa85b9d542844a9cd9554344c29e9b0d4c8c9aa550aa212d5f2623af4716096954ae35249388d8efc14394f4a1ca56516d3fa8ef584716d4238b04d50e53e287298d45b502339b3019ccce28729f94394dea08d5f1c582527fbb2d20994c38b6a01cb65a8e2c13071609c9e83f64ec1160e5b2d13808169b030f4d2d72a62b3e53135b63969374c87e7a626b4d1d54229519844b891ea549e552d1bea968df64a9dffa4e65a12831ac939906490cba23ac10523c6d0904c9f47ccc58e5b2cd1d60848eb04046826ca3208ac72d9648b0367)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (71, 0x324ab699255b2c92ad864093b31e49d17d8c84c6e0f260d50986750fd8ad162c1aa156229e2b029b0588d1b4c3646e0cea1b3096689835428bf49d26053602fd2845814d84bf49ef2de5011485c40a43338bf4a6f5fa53f2fb18e97ac962bc19600cea1daef4f51755420b93bf25c492a2de9fb96f3334b12af3550b452c4abc96c71d0b58de75a180eab8ab6d5b2e10b238ea3dcb47acc6bd56471d2b12af4580d9b21409b50a04d885026a428135a1409a55e061eae2ac84c4d682b8ab252a2dba9520de56c711a4e6bbd0a04d08502674281332b07e710900b8ab85cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x856b0045a24022d4ed2005e68e709b4317099e9b84ce45c266e6e133049359731bcca924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0x740b343a058b8452cd0ca922673973d8632521cc2d1ce52e7b72012a38e1355c404a8e1e916704d8037c4c89bc3940dd93096d807f3720d89b6020ad854d26d47aab6753b1b0a9d8d70c4f6b6a693543d55a909c0d38c4f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x42b60022d52e08c4f764d973ac00add40048e98039)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x1b0a9e0fa5bf07e87f4361a7b9f89f90f8b0407c58213edb2cdb3a862f75eb17d21e13e54005eea8acf1cfef7c55083dd4f51eca876f58c5d6c2a69b6a3d49e80f0ad9d4c06cea773cf5759b0a9dad854bf776701bcbd7dde3a73cf0d4e26a426f3bee8c9dd9c5eed0267)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (67, 0x45a3d8e2d1e43170940740a4c3a0510a2d5a86e81492740a1904932f9d0282115af8c8a26de44eda7224c7611268c8837653c00b41222a9af06eed97d2de11ee2a4210dea9001adc876cdfc00b3ea0dd36f0edf1b88069dbe2a8460035a6fb6937800d6dc3e3f3e1db5cb002cf980168b437414a005a2b0cdad172989fb6a3e060dd952d9d4f17298a042db3d6146e3109ccb18437ad3e53f19ca6e45070d3183765441574f1ca62830302393ac1e79d60b3208053103023a8142714041195fe5593001ad07f95643fc9925fc01a6ed02f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (29, 0xd854f18f7654bf4c502379cff1d6ed28de74cc72da7e3960931cb0488de74ac6f39adf6d9551ae4ba7db6793615351b51eacf407866cea5fb6753b632abacd854ee6c2a603bb3825e5ebf0f1d39d8c6d6e3521385df7460eece36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x125a916922383c72da8e469a5f22dd6490f3e5bedb405b0a9e4fa5c047e8842361a7be41de691cb04e8e58263edb2d5b3a8651ef3b57d21f13e54001e5ebd4f1cff58e550abeda2c5eca87ef58c626c2a6ab6a3d51e80f0ed9d4c16cea77c7ddebdb0a9ded854c17767033cbd7e5e3a740d869eb6a426fbbee8c5dd9c66ed026c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x9be6c049822d26c6a31260af99ab0934982baa4c15f135614493056cca96f36001da93054f48378e23e96f34e11da9085abd80075f4c153ce0de3872e51a48e5825c216afa001d7ad9d4359a7116be90e89f29ffd33d9a078e7f8c72a85267b344f654369946044003b9a620e670dcfb87ac62fc003b9654b690e510836b87bfca97011b3a9e4e5108484e8933e53f160e1a61085af9842cee39442165008190400ac9402093fcab6e001dc0ed026b7f002e4a96f0a4c15213054d78f776cc7bb29ce15a09085ab19304e74c1535a0de3852e37888e5823c216aca4c13992f555a97201ebedbb6a4c16432d99f39305884982c825980592bdabb7287f3b5c3df654b7e0d9d4f07287f44a72515f29f88de0d00842d75c216715ca1fd32804086d8040ca010464f41fd260ac4),
      (6, 0x24c12450dc95a9c0a55c9823624c123d2f555d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x50cf748dfa6306fd2f99521f141bced5b0a864e816ca740b5f9bf9e7e7e7b6306f3b4a5f4cb4fcc7b5d02d92e816b89f9edad29bff693e79d48f04c9521d151d88b5b0a86b3f3d5ba32d18d15278a8a94331cb6a18e5826cfcf5868cb4ff454a56a2a53d3a05aa9d02d1f4438eaa19f0d41bcecdb0a81d2a43c2a0ef58b6150c5d02e1ae81702a17468cfcf4ba83afa9403d4a9f98733a05c31d02de73f3d319f32564f5c82e318056e816868929d94494ed67794213ca6c29de508ce8ab62728bb13945db)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0218
