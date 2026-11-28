module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0015

private def images : List Nat := [
  0x184e232295ccce8100254d2c01146121ed9c004708d05b648941a243cea20080518486ce2e0104c549e74c5b279a0b1a4808bced9a480128045204674db0100c4549f14b0023208a8bdb26100a939233c402418046456e0100a639233c670699cb1a48012904019b38ba00311d258d2c038903090d5cc80618487cd70000ed7a48012802410065c5ec0088e332295cc006008a3bd020000a231233bc80518487b67000086121ed5c1028008a7c986409402323371880509127b6069c1c81008a3b404508cc8cdc833a00129b349004508ce8cda8008c454a2f6a1424008c8cdc613a06011534b0024008a7c58600900231f159848800ce5cd840118233a6b8204a400d06cdc4748c4009514b26f6c5420112784d0a1008c3be1372040228ed341c2011526a00a208d09b5e850a4023229718061388c9a5701314401a134b8122204672db02280c741233cc0e21848935707018684d65408025008c8a5c6849c81008a3b4806184884d6e000c20114f6a0003004a6bd24000697b08032c805184874e2c71a00121b251080608ce9ae084ac738b880335ed3ca292004a12204019927a840311509bd2c100c44426d7a9e91c64c200cb024717b08032c8a0498e48cf1008ca232297c9401119289d2e12904019d38b00a1308e9a4f112146011d36c04051912795b014106011935b8c88080464dea80a403396961002220ce9adb0038c4009514b0001115079d2c0088664a295b8002204672db0201461220d9b800218488356e6100a944ef408c0209106be4a008c4441af92804508ce9b608000823396d82080508ce9b60800002011476a0000090d3a88000002534e920080309527b6086100a9c4ef408c0209126be2a1008674d698b080119914ae6e30810434ab9b802311126be2a02882441b371980238d058d33008c4549e98b18403a691ae061008884da77a806111914be4a3080e82ca99b0440214f3b67020142441b371804508d09b5e800082441ab71800208d05b5e83005074d656a006111527b60801002441ab71880508d09b5e80000a100893b4061208a8bdb201006121ed5c0c01220e9acad0184822a4f6c004018488356e20148119d36c00002040228ed,
  0x1142441b3719af3ca292004a6ac734c08033e291cdec200cb14dc6011514b004608ce5ce0801182341737a002311934c5ea0090453cf19b006700486c144034f07a4801280b1c52e200cd008ca231317c848810065cdec4ac6d9c08033c04518486ce2e51010931233bd440498e48cf103220228ef408040414c48cef03ced8a480128485008c8cdc61214023a3369804909106adc6011c684d6d4084a6008e4ce06341c023133509d3310025452c23140121f381a4f42840230f171a6023131508067008c4c5420304401a0b4b8805399338d30008c474d698b0805325138d2e64dc4009113a8ce800486c94400944644e99b88a6080684de8038860090d5c0007118919e2a0380c22a271a64d82040228ef63a60228f140a48789513b080]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g600 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g601 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g602 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g603 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g604 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g605 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g606 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x184580308d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g607 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g608 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g609 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g610 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x2549a0601be0ac47412a3f0180c702622c03297c0657a00c2ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g611 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g612 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2ea410500c409621e112dac2218403b090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g613 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1e07b43c5308743070d6398112db8221850671df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g614 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf1a281d39843968fc6c4e70d49d119293419c4746206f8b8a60163c022b26f852e3f874b6c1397d824270c44294880bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g615 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x78a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g616 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x838458ff08f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g617 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2ea3f0500c709622c452bd08a15710b08d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g618 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0xf05481e0af43c5831242a40d63a2452c188a15e91f1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g619 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf1a2f27388e4d68bc6c4e68d49cd1928fc47c458960638b8af71638fc2b271c52e3f124af71397d624271c44294080beb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g620 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x3c157078af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g621 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x838468ff090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g622 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g623 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g624 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g625 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x1960c030a900615e9571d1290548520af4a45831431d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g626 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g627 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0x8402a108065a0cea84095be812b74fd49c1d07b53eacd67a07b8f2d031d07b63b8400741edca18a09cb1793962f86ebc20e0dbd1b9a2b36d6e06a431cd152b99e3fe3247f4634354c15c79791162eb4c05bd0c4b398615c226)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g628 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x32a3006122a302274614e88ac29d1385ea1b09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g629 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (80, 0x64841cc908a9921020782316483de1e087c3c0eb8781c363a32cc44629888b3311d85623adec2225544a353040bf5116e0741ec9447ec3040b25fb092bd04d1740bdae5d493a0f887d59a4f4106ae5d443a0f8a7d59c17289f1a90c05ca24c7ea4e8c6e6a1d07c65b84947d59bcc686b2d710a5ae1feb3c4b4e58bf2894685128d2b014c15e14d2b23ce511faca23f5d5e14c2b238e55d36ea8baf94d4a62908b252116263152d444f1288ea650a8a09f716ce0dbb276a544d56ec6a4394d1526264ace33c7ca94172d2d26725119031a1ae60aea526ca1a4734848e68c91c91d23922a388ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g630 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g631 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x32984060f69571cc66060ecc0c29985b732b1df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g632 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g633 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g634 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x6a630ed30905a1856b3b0a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g635 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 12 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x3d01287a0270cc3f5198dd13cdac4784b08e62cdddeb5abb41d175c780e62cc9d013fb98b3b72e278e5c86dc58ee381f733837106e6865b91f5b792c86e47d4da6cf8bad6300ca530183cad80bfdb05af35f0b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g636 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x2227f0444fe2889d54f9463a33267ac10d4511e50a23ca9f28c64664d15656e6b0434a2adbec55b808b53dd156e2a2d4f7c55b828ab719133b822676fc113138893cf0fa97e1f530c3ea6386de28706e01ff4f726ab723521a068a9853256799e3994a0b8e969345288c618d0d233d6e6947619b4d971c1b822de85f0ad20611993c1f330822655023b92047713dd32b811dc1023b7dee995406ce3383714ffa7bdfb4983792d73454c6fa5179f2ec43e5d867ba628f74c4db4d879c1b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g637 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x2628714c50d097a5af2c2b4258567cadb2e95b61f044c52535ba4a6b72935260a251b944a382c054a7c8b92ac8f55447f0288fe27c8b8eac8e664b4de48af149059c7133b922677118c54a5113cea23aa942a2f47a9bc3836fa9aadd0d48711a2a5f4c95a0678f55282e4a5a4cf4a231c63435128ec416f4308e685f1ad13a0f993c1132b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g638 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x15a29deb4535568a459c05ab595b76b2b6855a5d19c05c4a251bea2280a88fe13a0738bf612aa81d344cee1318a92a2279944754a85456a9811a7d59d4f40bf1f56833f40d26a42e4fd03818dcd35b84927d5a08c6869d1f293a3e51744cdf4e5890c44fe39e1d375129ad44794ce810ea894d27d5a469e5ae2b2b205faf91380b769861bd30c3a899dbd1127a274089ce02eea598654b30da9661fce02ea3eacf47a0538fab429fa0673521627e81b8c6e692dc2483ead08634346938de51f29539623f47ca368f94a51f28ca266f6e2c466047734e8119a0109b023b96845e7c08edd810ec0ef5b56801f0bbd6da9f4b9ede4b127d2eacf09625b80cd3a045e70179cdb1a39a61ef33ca8dc58a138b11b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g639 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0015
