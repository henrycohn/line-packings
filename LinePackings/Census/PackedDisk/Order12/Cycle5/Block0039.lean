module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0039

private def images : List Nat := [
  0x34a14200486beca14257200ce5a6ac15112200d06aeee4ccf165eaf50804352482004a7c6cc7100a9d99489c69040d6611d558d3371200ab14245a67028547119689d334ccf1656ef508049a46b756ed8180462a827100685e69b44f36be8a200488ccf56beca200480118a7184885eb304cf56be2a2004803cf16d64a20048100c4bd14c9a62f100c4bc90aa45ed008c8b308aa3e3310086a2912bb5f1711804d60695d6330044bca0eaa56d100c4a214cb4e2f00086a2848935f10100a9b99489c6910086bca0eaa56d62ac28100693ea9008c861154bbe33029828100693ea9611c09d9424522770082ac0c895dab3080aac112bbcad30808aba12bb4abb11808d142449e71100c92154bc4ef059d511a0b2b648b80c49204aa45ed1dab25b606011c988086a284895daf7890a91804856eda880a81912bbcad05a8f22a271a66cb080871a12ab4ab05e8f1224d2ae06052cf1224d2ae06a880871a12bb4ab900c4a204ab45ed991808d942451e7a00869284885daf05e932322919dea052d32322919dea100c4ac10a95ded10086a314895df10114c92046856ef00906a288cb4e2f1008692910b55af300449220eb556d0118a8184893ef5000c49204aa45ed011808d142449e70008692848855af011c09b142452270080a81912abcad0080871a12ab4ab308089d9d0ab4ab008c8a308a95df1a80449b8ccb452bb00449b8cca452b000449b8cca452b100c49d9c8855ab300449d9cca452b1180ebc910aacadba4728be8a200cca101682a4f48ced032847184885a6b3ddf24c68a1008c1cd357c6cc3008a1cd754c6ce3008c700829b148a5e27a29827100685a690205271a176957503096819d348d753ddb28be881008a1d5778a66e3008c04dd511a17595a83d5b07de481008a1de345a66c200ce3cd357c6cc2004a3100c9bad48a46b6bcf195e8a200486c4f3a3eca20048a100a7de5069c69b100a8b29279c69355cc1008a9c6c8aac6d826ef91804729828100695ea97100a9b2d489c69b2982710068566905dd52326919e2a7c4f36de8a20048510127d2d069c699100a7d6d069c696100a8da9279c69031c48184895eabbc4f36be8a20048044f36be8a20048a100a8b2d279c694ac6d856ef9180403890408d2badb4bac6d826af91804510148b2d279c696100a9bad489c6901850611d6aad330100a8b29279c6902c6d826af91804600828d14895de71180e92216aacad3100cac1d69a46b1100a82254bbced055d711a0b2b64805e8f22a271a66ca00828b14895de7056d32322919dea031c491848a46eb559828100693ea9000828b148955e71100aac112bbced,
  0xb24707d64a200ccb1012542af48ced7a4749c6ca200cc7a4728de8a200cc5101684a8f48ced5101484aef48ced6101654a9148cef6101454af148cef5101265a9079c6951012652d079c6900904ab8ccb466b510169b99489c69232c08d142449e70118692848856ef10088a30ceb4d71019c49204aa46ed2004a71994bc5339c4f56beca200488a4745cecc200ce2004e91a16aa56d4081271a14bb4ab3bdb28de881008a30808bc2547b4ab1d5377c66c3008a1d5774c66e3008c1a5778ceae3008c3c5f44ceca1008c1c5337de8c3008a3080a84914bbcad2d5737b6f0300485b4af956f1408061181052256ab4af3080874254bb4ab9090a8180475aad2cd716d6ce300481180e44a16aacad01850b31d5595330184ea32d3595311180cac1d69a4ab1180c9bad48a4ab1d5b74ae703008e059d311a15595a8041d511a57595a87080881a54bb4ab800c49204aa5ded80044ab8ccb4d2b60086a284895df11100ea29969a4f11ce365a6ac200ce1100c92a968a4ef1100cbc9548a4ef6c4f3a5dea200487ccf56de2a200489c4ef552ed40804042573090d2aeae332911008a7de4804a903090d2aeee05a93119cb2b60803ad511a0b2b6486ccf5b3e2a20048159d5012095b64698086b2848a35f11ddf45b64601209a900a9b99689c69aa9828100693ee99900a8b2d479c69331d51008a9c6c833a0c1008aacec8332d31008a8be88b0086a2848935f18100aab99699c699090a81804756ed1d52e5de0401a4d71a082004a95e8c619d02004895e8a059d52326919e2a059d35118919e3460086b2848a3e33a91c09b14245a2771a12200486de8a4ccf1652ef50804129163008c8ceae122123008a7de8c1224a3008c8de8e0515730912795b03424e1008c4d6ca12a963008c8a66eb11c09b1424522781a482004a7de8c91a0e40804552ed040d523ad358d2ca2a426100675a2914117200ce5d66c0114c408ce9d6f0bbcf16d64a20048009065118ebd671]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x16a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xbe4e10a96e309ca7f081275079e5e069b2a05e4aa0416c703114702610401849a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x1ba64e1ba64f1a8642188e1e19862e188ad913e144188af8188aea188af913e126170ee016a64d1582230f8d5313e2930f8d580311480f8d54148aeb13e29012dd610f8d5911e105108b780f8d570f90d60e59900d808f0c846e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x1ba65013e0fa188aec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x2499532592362499522499511bbbe41bbbe31bbbe5188e1b24a65123862f228ae9079e61069c36228ae8069d9621344e188af31e8d5620e28920e2171f73871e8d551c1da11d67b41c324913e11a188af713e119188af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2c189a2c189b2911da2bc9cb2bcaf53362f93362fa3288f931c5400be4cf30f2392f67b20be4e50be4d42e4d200be4ee0be4e62dc9c92c21e02ba7ad05e4a92ac857291eb409d0aa26c64d2826c327e89809c72b09d04026c5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x3605b13505c334072834072c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x5e2d6b5dca6061da866064ec5f691b5e276c0aa79e0aa7a15e20d85dca6d5c4b135c27ab5c27ef5b9d785b9d745b9d765a472a59ee8058c60457e2925664b2511973069b1e069b1d069b23559b3b559b3c54196b531d62531d61531d5c521e58521e5751197250473a4fce114ec5e64d16914d16924d16934c169e4c169f4c16a04b49493d930b4ae917499dad48135847c94c46e954451d6c4403704383a742836341845240049c3f013b38933e3e206c3d8d940008ae000ad63b933c3c935e3c93403c93613b933d3b93373a80d9390634389251378de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x61da7f7e304d7abd617d704c7c73ce7ab1ed7abdb57beffd1896b81896c95dca1961da317abd5b7673b47abdb15dc9e279699677d43578e22d75c3a277d4327673b575c3e21896ca74679f1896bf7452f97453181ebdd272b8e96c9af573aaf4499b3648170816aadb72b8ea71168f70830f15826915826a15826b15826c15826d6f818c6f818d6f818e0f9d996e69540f9d6c6e53e10f9d9e0f9da46d4cc66cad6b6c8f576d51296c9af70fb1e6499c7c48145811f386499d9c4816c46bd9950f9d9a0fb1f661eccf6a6cd16a6ccf451d6e0f9d6e0fb13069f209685adb0f9d9f0fb2460f9da50fb2524383a94383ac6682cf6682e14383a667840441845166833b0c855166833e658d510f9da30fb24c64738663bd4c0f9d9c62046e0d811b),
      (20, 0x1baadf83286b1baadd1baadc1baade1baae01baae11baae21baae3819f94819f93829601819f95801cda1896aa7fb8ea18968f7e36a15dca7a5dca56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x8e90db1baaec1baaed1baae71baae81baae91baaef1baaea1baaf01baaee1baaeb1baaf11baae41baae51baae68d88608c8e67819f9b5dca188b3d9461da287abd598a72797abdae5dc9e113f38589a9397ab1e788d99e78e22a75c47575c3a013f38213f39375c4ce75c3df7467a41896b974530174531f1eb2371ebdcc863f5b863f5a87f09175c3de84457b1ebdc1863c2b8551f1844567)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7452fd1e9d9d1eb23e1ebdd1941d77941d83941d7b941d7c941d89941d8a941d94941d90941d95941d91941d96941d924fce0192e11c98d5589773d31d529e94318b9431919431929431a19431a29431a39598c79598c596e2bb75c3e58445771ebdc695a4a696e6d484456495a49e9431979431984fcbbf93480e61d8387abd5c7673cc7abdb24fcba192f3ca7ab10f7ab1ea91db5878e1fd75c47875c3a313f3c57673cd75c4d075c3e47467a31896c37452fc74531d1eb2421ebdd44fcbc04fcbc17abd5a7abdaf4fcba213f3b07ab10e7ab1e891db5975c47675c3a113f3af75c4cf75c3e11896bd7452ff1eb23d1ebdd090b51590b51187ed6575c3e38445751ebdca863f66863f6587f09275c3e084457d1ebdc5863c448f7302844569),
      (96, 0x24aaf824aaf924aafa24aafb24aafc069c28069c27069c2c559c95559c9a559c96531c26531c25531c1f521e42521e3e521e3d259fa0259fa1259fa2559ccf559cd1559cd0521cca521cc3521cc25a4a7b5a503fa0b426a0b436a3f4f1a2d3e957e28fa0bea8a1f4f3a0beae9f62899e982f069d64069d88069d63069d66069d87069d8c559da0559db9559da2559dba559da12296b6531b1c531d86531b1b531b18531d85531d7f521e63521db7521e62521db5521e619e982e9d3ec89d421d504bc24fce384fce379b18897abdb09d34709c44e39b21cf7ab1e999ba8399bab64fce0c4fce0b4fce029ad3c99ad3c792e11e91dcfb91dcf798db5d99c16d75c47a75c3a47674417674c213f3ae99c1a375c4d175c3e61896be1f60f51f60f6),
      (96, 0x2592d12592d72592d5249a9f2592d22592d8249a96249a97249a98249a99249a9a2592cb2592cc2592cd2592c82592c92592caabc0971bbc3d1bbc3e1bbc381bbc391bbc3a1bbc401bbc3b1bbc411bbc3f1bbc3c1bbc42abc0981bbc4e1bbc4f1bbc491bbc4a1bbc4b1bbc511bbc4c1bbc521bbc501bbc4d1bbc5390b50c1bbc361bbc371bbc461bbc471bbc481bbc431bbc441bbc45a811cc259fb1259fb3259fb4259fb2259fb59598b9259fac259fadaa41faaa41fdaa41f9aa41fc18a0d7aa41fbaa41ff1bc200aa41feaa420118a0d6aa4200863f641bc1fe1bc1ff5bb18c24ab0024ab0124ab0224ab0324ab04259fae259faf259fb0a91f2aa81eaaa71f7ca696955b9d84a69698a6969c5b9d805b9d82a59d8da59d8f2296b7a4b8eb),
      (19, 0x249aa0249aa1249aa2249aa3249aa42592d92592da2592dbac9a8c2592d32592d42592ce2592cf249a9b249a9c249a9d2592d02592d6249a9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x88d9a00acff12e50002df5ea0acff55e16c22e507e7452f80ac6dfbb0c12bb0c13ba06f03e130b5dca6137c6b86064ef37c5f63e12395e1af75dca6261da826064f15f64055e1971b98a97b98aac0acae80acaeb5dc9e62dc9eeb8861a5e16c4b29b302c21d62c21d72c21d82c21d92c21db2c21da2ba75f2ba7b62ba7b72baa452baa472baa46b346f44fcbb64ec5de91db5cb7e759b43752b346f5b6c8094ec5dfb5d0d0b5d0cfb437513b93383b933b3b933a3b9339291ead291eae291eb0291eaf291eb1291eb2b2999c5dca7e5dca6f09e46eb34a02b297102826c25dca115dc9efb1e8da2826c05dc9d22826c1b1d3c5af2a1488d9a2b05436af2a1527e8b1b0543faf2a131f60f2ae4642ad46aead46bd5dca6e09e3eb5dc9ee09e904),
      (96, 0x2bc9d32bc9d42bcafb2bcafc2bcbea2bcb3378e1fe2bcbec2bcb35c56560c91d9b2bcbeb2bcb3474531cb349fe4fcbc64fcba73362f64fcbb5b1d3be91db5bbed9a33362f83362f71f60f37452fec88bab32895f328960328961328962328963c7c55731c54831c54931c54a31c54b31c54c90b513c6cf56844576863f67c5647b84457ec486cbc486ccc486cd863c4531c56931c56ab34a005dca0f61da29c366255dc9e5b1e8cd5dc9d0b1d3c088d9a188d99f78e22bc276d0c1f696c0f550bf1d721f60f474530074531e5dca0e5dc9cfb1d3a8bed4b9bd75892f529c863f5cbcd0f084457c863c2c87f3018445685e1af55dca7c5dca6361da816064f05f64045e1970b349ff5dca100ac9bb0ac9c05dc9e7b1e8d25dc9d12e49ed2e4ffe),
      (28, 0x2c188e2c188f2c18902c18912c18952c18962c18972c18922c18992c18942c18982c18932911d12911d52911d72911d62911d82911d9ca188bca188cca188d2911d22911d32911d42bc9712bcac361d839c5655f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xdd063bdd063cdd063ddd063edd063fdc05aedc05afdc05b0cd0dbccd0dbdcd0dbecd0dbfcd0dc0cd0e06cd0e07cd0e08cd0e09cd0e0adb0627db0628da05edd90d85d90d86d80d7f819f96819f99819f97819f9a819f98d79f62d79f63d69f3ad5927616aad816aad916aada819f8d819f8e819f91819f8f819f92819f90d5949cd59277d04601d4be98d3c9c9109788d2c5e31097891097a41097a5109773d11202d04600cf990ecb1915cd0dc1ceb01dcd2080ccefa510982ccb1afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xdf059ede058bde059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0039
