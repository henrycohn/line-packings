module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2602

private def images : List Nat := [
  0x88276618545110e98aab718178208c1b131952c4019cb582b37185661110030698d2460114f982f1618545110e00271618545110e88af4618137208a00ab1618137208aa0af2618117208aa8ad2618117208a0127161857a290e50af161014920ce01135b41c6129934d40474ee71adb0509f1bd10c200d24cc04646e71aeae50ab37100cb20d0b444022a8999ded7546965a60341658dc0454aa33bda87d40454ac33b60850a7161017a20ce50af37100ca20d033af240810a308a3428a2004eb490d9a404646e71aeae142ac200c8959cb14aee200c8a360b142ac200c895dcb332481008eb515171973a5a040090d332881008eb4d518a40465a671aeae04e365118675523132703008aa59c912aae30088b459312a6e30088a5991332c8100907555333288100907595393c801228b69e363514400910936cf33aca100928558933a8a10092859896c402452e579e6a04135611c234aeb71af3610158204a4c40464ee33be8aac44022ac999ded122f5718109288c122b7718109288c15584019d0bae6904af03090aa3da505608119ccb4d6535c801228b6be3315606011ccb4d2b046ac22a68b3ce3359020114cace2f35c801224bab5f105e061224aa3da5055c61220a95da5354801224b6bef1b2404646671aeae6240474ea71aef0359020114c9c68f159c60118aa46690550233aec8cd65354801220b9b6ef3598400948a3e3371975b42440090d05e6c23aa682d238a40464ea71aeee351840094893ed16444022ac999df40562a2326675d2335c8012a8d7c66915c80342af6ad331548033a6dbad3135c4022a899c5ed34c40232cbaa62f14cc0232afbc52b74c04626a33c6ca35c8012a4dabe2998ab67100c520d099975b3a040090d0458455a68a3ce303446856e9595f2a8af37100c520d00248cb4e2b19df415404646e79a56e00ab37100c520d001973a3a040090d1548033acd5a67114c80332cbaa62f025c465a7138d7599af46100e8204a15480342cf6ae6914c8033acdaae29a9a766100e8204a14c0672ea54c6cc35c4022a498bead14cc0232cf8a6ab02404646671aeae01a756100e8204a0444022a8999ded3324810096a454f3320810096a494f042ae3090a95da5332481009675151a440255a6579d2c60ab371016520d0132d030092551c9638699daa034165332881009674d51132b030092559c91228c300968494f12ace300924519112aae300924599193c02452e569e2a122f3718158288c12275718178288cbc4025526579d2c01a76611ca122158bc04552e33b64871a75610178204aabc0244ae569e2a012f58184e62912012b37185662910,
  0x58a75718178208c58af3718158208c882f4618525110e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 6, 7, 7, 6, 4, 1] 5 20 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x10d54010d59010d57010d5e010d5c010d52010c55010c5a010c58000ad9000af8000af9000b20000b21000ac400076f000793000795000b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xe1e000e26000d89088d8f078d96078d9506e3ec05638b04185f04185803e41a02983e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0xc8ac70c8ac60c8aca0c8acb0c8acc0bce900bb1e10bce8f0bb1e004186c04186b0acf700ab43509987b09987e000e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x161eb3151e820415170415ae041545141ef7099b930e21dc13218d06e3ed12e3f2116fd110e78b0f19260418b00f191f0e2e51099b840418a20418be03e9270de79502984a099887)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (94, 0x4a96c64a935a4c498e4b47db4a94664a94694a946d49b45b41ceae40de4e46366f45984e47c14140de0648ecea48eceb47ba7647ba7336352e46302045a189441b2843132f42a17e41cead40de2a3f26793c919a3eacc03eacc43eacc83d9f4e3c9e803bf3a0351e603a610e351e5638d1e639417138d1da351e3437e824351e3636351e351e3234eb15335c0b324c073343e9322a802e6cf52c6f5a312ac92c6f543069372faa112e6cf42e6cf32c6f592c6f5b2de2f22c6f552c6fad2ad0ca2b53602ad0cd29bd3f286faf2745e226b76b25052d240400234e872331d02310c6220b501b245221e4bd20e84d1aa8671b1f861f678a20e8731f52e81de9391e45531de9381c0dec1b3ba31983d31a8e2b1983cf1884e21702f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x110d60110e3010ef34e8f224d8f5c4d8f5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x5acb8c673aba5ecbfa5ecbf966a65b5ecbd75ecbd665d17c65d17d65d17465d17562304f64304463441b62306c62306d62306b5f21de61218f5d48545ce7565d48536053555ece8a579d425d481a5ece885f2e565f2e585f2e575d483f5ece525d483e5ce7554f368053bebb5aa97c5aa97b5bb8915aa97e5aa9815aa97f593473583464116f6d556ddc116fe9546dd6579d325064a356b9c556b9f33636335064a250649103e92603e9284f368153bebf556b21546b1a51e37850647503e92e53beb3526ccc526ccb50637850642751e37550642603e92a4f367e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 5, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 0, 6, 7, 7, 6, 4, 1] 9 479 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x734fcd73505a6fc590734fb873505273459073468472df9f685f2770df9870df9f6fd05a6fcfcd6fd0526fcfb871d9e56e5f946e5f936e5fe66e5fe570df9c6fc9856fc95a6e555d6d35186c246a0acf4e0bcd310acf4d0bcd306b21096a11bd6947300998776c24696950436950426950af6950ae6b21036a11b06a11a269472c02983c6950b16950b2686faf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 6, 7, 7, 6, 4, 1] 6 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xc8c46740636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 0, 6, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x7c0d897c0d877f05bf7f05d3828d95818d8f828d96828da0818d998005b57f05c07f05c17f05d57c0d8e7c0d917f05d47f05d67e8dea7d06ab7c0e1e7c0e267b809d7a05d17a06427a06417900487885ab7885aa7885a57885a77885a87885a67885b37885b277804676858c758589)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2602
