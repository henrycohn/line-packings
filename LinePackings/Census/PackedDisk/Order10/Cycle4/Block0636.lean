module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0636

private def images : List Nat := [
  0x110233a335b542011913a66e50804744e99b4483008c7c66b44142011d261d237c66c3008a74d020119051d0201a0d2ae6e0114244a0d79cc012213595af741020119251cc050912695f1508c023a299b5af8c9424180401902549917948012a5149ded1200463cf19ac50019cb2a66c839020119251c0e40804641470110233a2b9b4d01008c5a66f008c0231e98ac801214f3b670010466452b9b8803090e6ae71008c0229af8a404119d34adb0120803317193dc61008a4c64d408067b4ab9c04a200ce6ce29100ce84da55a64a0119138d2e6280474ce34c002819d362565508c0241c99b5528b04033889849ea100cc226137a84033089010c2439ab9c4d00090d2be4a00880331698bc00119914956e010467452b9b40222a1369de9018402292f834060094d2be2900984549e78a404408d072e6d00944649c989e507a84033089010c2441ed9ac02200ce6ae29041ea100cc22480309107b66b008c02314f8a4805327148cef201528bd233b4808398999c6b50880339b34c404309107b57300880339ab4c448019ed2ae7092a2c100ce2244a300907266d9b62a100ce2240c119d34957033840229319358e2004a44a2712880341ed9a448200ce6ae71120c0239919ac0d8a84033889010c244a2f6ae4d8a8403388901102341d35b40a0119138d2e201c6121528340411a134adaf93144008d043e51510023390d64d44008d043e4d8a0403388a94144008ce43400119d14956d84de8100cc22a12510023390d041e8100cc22810510023390d0000463ce34ae500114f38d2c1218401a715bc48510069c58f011c811a1262df20115138d2c0126f40a0c32c049b902830cb7a8ed9c002415ea3b650009057826c30950416007204664d651c12f9308032d86510029c10f6026e30950416130114f38d2c54804644e34ba331a5ec3008a1026e4119051c100114f38d2c00984019d15a451019922a5ea70a4c3020a225426100684dc980944019d2625910115219de871a081026c2284e019922a62a7b0698cc065944e200cc5a632121860126f544483008a6be516c0ef92840225c29b0c082889121860127053dd03b64a1008900944019d162448828809b8cc,
  0x52618044414f12144019d36440482046649cb01102331f19acce2004a4365101102339919ac808aa4f434e3101c8849476960b1a66e3008c2026c5450f38d861008a4c64f33080121737422a0119338d2e71840231699c44a61006441d3508c0231f19a4ce408046455274c698b0c0228487180454593011861221372d731a60e3008c7020612152695862004a449f1018801290d7c4483008c53e33128c0239898ce488a8403388c618801291093d42200ce6ce2950102341d3694483008c53e51018801290d83dc62004a4365104469730c0229731a62e3008c61880121737c412119914956e88dd34acad301c09b08a444e3018801216d7c4483008a6be33019020119153d028180464dcb718801216d94406200485b60f102082299279c111a5ec3008a1398601112545b28a0403388a101c664d514966c510023410f03144008d043e507a0403308a708c0231528a6707a0403308a101045499179cd0200485b5f248dd38b0ea20050200ce6ad3304d44645233be408a88c33923330402292f940ce200485b61201942449a57c44a3008c7a6330444664d255b8cc1008a4c64f3200253cb193186200485ce0f819020119253d510119338d2e5300474ce34c0ce1008c5a6717198400912545409b08e3412341942011d36444a3008c7c669809c601152625701a66e3008c819020119353c487180454991038698b0c022a4f0119138d2b9b8698b0c0229d06180454d2348d7193880335d14080464947201cc9a6271ae4e618045452312006834ab9b9c62004a6ce2982142011d261c80931c982c67128c023a299b48063a0992c67839020119351c027119389d2b0098474e0b49ded3c64a10089]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 4, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 4, 5, 5, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x1980013d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 4, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2c3f80487f0090fde121fb82c3f78402361001042000282c3f987c5f40e09e21a01dc3050302462d0c140a161fc4122fd8587f2048bf80d03482c3e1850095090f861003481e04a834236050c160917e00e0410105ec020bd60417b4082f500b0ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 4, 5, 5, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x18940c121fcc243f90487f118940a3918b4762fa0e45fc1c8bf62d01dc562788b860b1c8bf03617b06c2f50d85ed1b0bd6350eec640030b872d0e09de1a01d85c3480c4a04170e5e2e1cb814348028691050e5a2e1a441439702872f050e602d01d85627781c00a1487762600184b87508b123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 4, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x2200f44401d08803792407b23075e4301b0860391100d022015044032c8804410c08021810c0000c40001790408d1f81d80000c0000190001120002383d003c7a00480011b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 4, 5, 5, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 5, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 4, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 4, 5, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 4, 5, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 5, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x613f0cb698996d3162e91305b4c48be97b17d2f72e912c5d2254b698b96d3152e91325d225cb698a16079a2911b8522374ae43c1488de2ae1ee52237ca44701448762890ee4ec68c9b8cb92f09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 4, 5, 5, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x18823f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x381cec761d290852e984fc43430c6761ba118a512289b544c9b4686190d0c329d87a0404bc086676456cec9f65e03c83d68413dcec3d09e44f74166108407ad0590f9a18533d30a46ccb88f4c301d87a3404bb8761e10d0c2a9fae183d30a87a6168eabeb0ad9da3430ac7d9784d0c2b9e985c3c83d47907a0de2f41d86e93b0e96615124ec3d21e44f63b0f0a755f54d0c2c1cab26381cd268617cd0c2c9bd2d032e60e6ccb8cd42d09a916b3430bc672da0cb90f19721c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (50, 0x19252f984b4a6300ae9d0be1883d330a5da592e68c066ed60b98ac1737582e64b05ce17c4daaf59d35dc64ab952256f2efad2e20592e6a728c7160b99ac17395700fead1e8955874aa70eb2ae1f09613b8ec3751d874c539296761e9cf227a1d8787529322a2c5b14395224b2b64f97aa72ac853a5a9a68bd24c2e6c96292129982a4b2b449656a9007691f89492f09f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x318229630406d708cd9e06829c13b603402fd78cdf706cbe5a1f7b52b0ea2265ea4553d48a97910ecc451ade11e438a32f6033f8e4ba95def1cbb5a4a76b424ea22617ae21ba63db5ca90ee78f71c975338a3a739470ce069d1c0d3b2b80c556a8ceaac451538779570fc6f9098da22d12c2819d89e3539d3ca72598eca3637052f3b1fb2da22cd458dda872dc6c632e9f2f6ce55b5b5ca794d17a2d4aea12c53825330f32e686d3cc4da0185b3c0d36601a690088d9788112f0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x382330763a9508570984fcb8eb1f0762786349a446087844c9b31771f62ee409d94658947c086716856e2d42e3e03c8538f914c4eca33370531416694840a710592444a3fd3d5d7a65cd262ac6e9d946889479c763f5a251c74469b73d5d7d0ea531b44590adc5b8636ed0b8f96112674188ce3c8534790a61f22a59d89e23b1d4c615140eca34b705303b1faeda22c60b52a1cab763821cb02a931a95d4be50d732e69065cd18d42e59a9190803286ff2b38cb923997245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x64855cc92bd0c2184184b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 4, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (94, 0x2aa5c2ce5ef9a9081d397be272f78ce5ef09bc62726313eaa7f64e520ea90811394836729034e520594a7ab50758260a8254115aa822b32b6cfe9ce63d30b249cbdd1397b9e72f77ce5eee95b7fb378c1a4c6284e51fd9ca3f93947e6728fc4a53e594a7bd4a25b2944b5c4a04b9e91b5492604e0d085249393833fd397b4272f67d1e29ca2b44745687a5d52c498c0e08042010083cf20dbd0c0e4a181c7402dea805bc500fe7a01fcd2b6fea7f46a4f48db9d13ef397b0e72f614e5eca9cbd932b6fde6f17c4ce9df9a547933ae0a6153acadbf897544326314a4c608498ae90683100d05625aea5cb5d4596a2832d44a656dfcca698b93181f2514223e48447c9188f922f23c6aa42423c7c921)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2ce0d459c1a7b383696706c6ce0d959c1b3620cbd644e26c26c5d8c267620cbf613630b09c217cd5e3c83cf5fc81abf902d7091aac11d75823b2b848dd7091cac11db5823bab63fdd608ef620cc15823c2b0478a8b1512763504ec6a6ac0be23f18f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0xadc5415b8a33794f6de7a00ad08715a101814d82567c38adc4c95a0513794e2de7a10ad07895a04f814d96944ba44a3ccbf9614706b0856e2e515a15080422790a6efa0538adc61bda4da2b717ef27805d40d8a512eadc14ceef8ec5d425c15a1202b423856847dcb1f89e925f4a25da251e3cf492d3834be2b71128f1fbd15a29b8d73326424cf214b500b8295a0492eaeaa7a4974f4e8015b8772b40866f298cd2a3d95a04571aeaede7a1c99095959d680d024e944bbb70532b6e3640d07d014c664ad023053197264252d40fdda7195)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x2b675e6f1936157ac159cb79d4f1b34da16157ada50d8680976f32bb49c19ce15b3b19381fc200311e41e9be80f22b676ef22ac6543caa50d887913d72f95fe543ee159cb865c87694362a025d9c7ae0870671456ce94de324c9c10790a5f70ac1d9e41e6c7ae0b8c38830abd7e1583cc5a8a5890ed6943631e44f3c3e55096071b0ac1d60f1a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x554b8315b8aa1c70f2aa7f58ad08815a1022e63245683f0d486a0e389a1c41e45683c871074a512f54925e8e0d16871c45a2b45a10084efa051d00b83a01fd62b70f038840871c550e21100d0326944bdb70538a492f61003274229c0342130531921c41fb3c0518a486a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x1c2069b840b47082a8e1050fc20ad38411ef041f9e0842b4924ce92743524932a49d0ac6027a9249a524e876b8a1dbf02d77ab8e9c0e54d9a97a7039258c0116f571e381c7a70136376098528601a50c705b362b2a40616cd8ea50c6fb9282cb66c6e54836a50c054a18e76c4496247e22911e5a869fb5af73685a7fd213f3ad47ef5a8fd6d53d8d98ae7b02de7605bbe85a40d790bfa86a235af60e85aa7d43519aaa8ef42d20e909ffd21365a86a374ee8fc95a13d21363a3244b46488e8c901)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 4, 5, 5, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x38a03bf14076)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0636
