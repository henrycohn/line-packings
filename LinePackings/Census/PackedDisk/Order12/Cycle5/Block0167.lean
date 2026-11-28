module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0167

private def images : List Nat := [
  0x34a142004b435f614257200cd72d3515112200cf835774ccf165ea57a840352482004d53e367100a9d988a44e3040d6611d2aac6971200ab146122d30285471192b44e94ccf1656e57a8409a46b756e56c0c062a8271008342f3b44f36be89510028ccf56bec9510020118a71852442f504cf56be295100203cf16d64951002100c4bd14e64d31100c4bc90c5522f008c8b3092551f110086a291095daf711804d60234aeb30044bca0c7552b100c4a214e65a7100086a2850449af0100a9b988a44e310086bca0c7552b62ac281008349f5008c861152a5df10298281008349f5611c09d9461229170082ac0ca44aed3080aac10c95de530808aba0a95da5b11808d1461224f1100c9214ea5e27059d511a09595b2b80c49204c5522f1dab25b6083008e88086a284e44aed7890a9180c242b7a880a8190c95de505a8f22a2d38d33b080871a0a955a505e8f1224769570052cf1224769570a880871a0a95da5900c4a204c55a2f991808d9461228fa00869284e442ed05e932322b48cef052d32322b48cef100c4ac10c54aef10086a315044aef0114c9204e342b700906a288e65a71100869290e85aad300449220c75aab0118a81854449f7000c49204c5522f011808d1461224f000869284e442ad011c09b146122910080a8190c955e50080871a0a955a5308089d9ca855a5008c8a309054aefa80449b8ca65a29b00449b8ca65229000449b8ca65229100c49d9ca442ad300449d9ca652291180ebc90c85565ba4728be8d51006a101682a4c7a467032847184a442d33ddf24c68d508041cd357c6cb618041cd754c6cd71804700829b146452f1a298271008342d30205271a14bb4ab03096819d49a46b3ddb28be8b408041d5778a66d7180404dd511a09bacad3d5b07de4b408041de345a66f610063cd357c6cb610023100c9bacaa45236bcf195e89510026c4f3a3ec951002a100a7de48834e3b100a8b28893ce3355cc1008954e36aac6d826e57c8c0729828100834af57100a9b2c8a44e3b298271008342b305dd52326b48cf17c4f36de8951002510127d2c8834e39100a7d6c8834e36100a8da8893ce3031c48184a44af5bc4f36be8951002044f36be8951002a100a8b2c893ce34ac6d856e57c8c003890408d595d6dbac6d826a57c8c0510148b2c893ce36100a9bac8a44e301850611d2b55690100a8b28893ce302c6d826a57c8c0600828d14644aef1180e9220cb55653100cac1cab4d231100a8224ca5de7055d711a09595b205e8f22a2d38d33a00828b14644aef056d32322b48cef031c49184a452375598281008349f5000828b14644aaf1100aac10c95de7,
  0xb24707d64d51006b1012542ac7a4677a4749c6cd510067a4728de8d510065101684a8c7a4675101484aec7a4676101654a8e8a4676101454aee8a4675101265a8883ce351012652c883ce300904ab8ca65a33510169b988a44e3232c08d1461224f011869284e442b710088a30d075a6b019c49204c552372004a71992a5e299c4f56bec9510028a4745cecf610062004e91a0cb552b4081271a0aa5da53bdb28de8b4080430808bc24aa3da51d5377c66b618041d5774c66d718041a5778cead718043c5f44cecd508041c5337de8b618043080a8490ca5de52d5737b6e9818025b4af956e78a040118105224eb55a5308087424aa5da59090a8180c23ad52cd716d6c9718021180e44a0cb556501850b31d2aaca90184ea32d09aca91180cac1cab4d251180c9bacaa45251d5b74ae6f81804059d311a09aacad041d511a49bacad7080881a4aa5da5800c49204c552ef80044ab8ca65a6960086a285044aef1100ea2990b4d271ce365a6af610061100c92a8eb45271100cbc94ea45276c4f3a5de9510027ccf56de29510029c4ef552e56a040042573090f69575332911008953ef204a903090f6957705a93119c9595b003ad511a09595b26ccf5b3e2951002159d5012074adb298086b2850451af1ddf45b64830090a900a9b988b44e3aa98281008349f79900a8b2c8a3ce3331d51008954e3633a0c1008955676332d310089545f4b0086a2850449af8100aab988b4ce39090a8180c23ab71d52e5de0c200d271a082004d54af4619d02004b44af4059d52326b48cf1059d35119548cf160086b2852451f1a91c09b146122d171a122004b436f44ccf1652e57a840129163008f64675122123008d53ef41224a3008f646f4051573091193cad3424e1008b626b612a963008f64533b11c09b1461229181a482004d53ef491a0e4080c22a97040d523acd9ac69a2a426100833ad114117200cd72eb30114c408d174eb7bbcf16d64951002009065119075eb3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x16a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xbe4e10a96e309ca7f081275079e5e069b2a05e4aa0416c703114702610401849a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x1ba64e1ba64f1a8642188e1e19862e188ad913e144188af8188aea188af913e126170ee016a64d1582230f8d5313e2930f8d580311480f8d54148aeb13e29012dd610f8d5911e105108b780f8d570f90d60e59900d808f0c846e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x1ba65013e0fa188aec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x2499532592362499522499511bbbe41bbbe31bbbe5188e1b24a65123862f228ae9079e61069c36228ae8069d9621344e188af31e8d5620e28920e2171f73871e8d551c1da11d67b41c324913e11a188af713e119188af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2c189a2c189b2911da2bc9cb2bcaf53362f93362fa3288f931c5400be4cf30f2392f67b20be4e50be4d42e4d200be4ee0be4e62dc9c92c21e02ba7ad05e4a92ac857291eb409d0aa26c64d2826c327e89809c72b09d04026c5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x3605b13505c334072834072c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x5e2d6b5dca6061da866064ec5f691b5e276c0aa79e0aa7a15e20d85dca6d5c4b135c27ab5c27ef5b9d785b9d745b9d765a472a59ee8058c60457e2925664b2511973069b1e069b1d069b23559b3b559b3c54196b531d62531d61531d5c521e58521e5751197250473a4fce114ec5e64d16914d16924d16934c169e4c169f4c16a04b49493d930b4ae917499dad48135847c94c46e954451d6c4403704383a742836341845240049c3f013b38933e3e206c3d8d940008ae000ad63b933c3c935e3c93403c93613b933d3b93373a80d9390634389251378de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x61da7f7e304d7abd617d704c7c73ce7ab1ed7abdb57beffd1896b81896c95dca1961da317abd5b7673b47abdb15dc9e279699677d43578e22d75c3a277d4327673b575c3e21896ca74679f1896bf7452f97453181ebdd272b8e96c9af573aaf4499b3648170816aadb72b8ea71168f70830f15826915826a15826b15826c15826d6f818c6f818d6f818e0f9d996e69540f9d6c6e53e10f9d9e0f9da46d4cc66cad6b6c8f576d51296c9af70fb1e6499c7c48145811f386499d9c4816c46bd9950f9d9a0fb1f661eccf61ecd16a6ccf451d6e0f9d6e0fb13069f209685adb0f9d9f0fb2460f9da50fb2524383a94383ac6682cf6682e14383a667840441845166833b0c855166833e658d510f9da30fb24c64738663bd4c0f9d9c62046e0d811b),
      (20, 0x1baadf83286b1baadd1baadc1baade1baae01baae11baae21baae3819f94819f93829601819f95801cda1896aa7fb8ea18968f7e36a15dca7a5dca56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x8e90db1baaec1baaed1baae71baae81baae91baaef1baaea1baaf01baaee1baaeb1baaf11baae41baae51baae68d88608c8e67819f9b5dca188b3d9461da287abd598a72797abdae5dc9e113f38589a9397ab1e788d99e78e22a75c47575c3a013f38213f39375c4ce75c3df7467a41896b974530174531f1eb2371ebdcc863f5b863f5a87f09175c3de84457b1ebdc1863c2b8551f1844567)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7452fd1e9d9d1eb23e1ebdd1941d77941d83941d7b941d7c941d89941d8a941d94941d90941d95941d91941d96941d924fce0192e11c98d5589773d31d529e94318b9431919431929431a19431a29431a39598c79598c596e2bb75c3e58445771ebdc695a4a696e6d484456495a49e9431979431984fcbbf93480e61d8387abd5c7673cc7abdb24fcba192f3ca7ab10f7ab1ea91db5878e1fd75c47875c3a313f3c57673cd75c4d075c3e47467a31896c37452fc74531d1eb2421ebdd44fcbc04fcbc17abd5a7abdaf4fcba213f3b07ab10e7ab1e891db5975c47675c3a113f3af75c4cf75c3e11896bd7452ff1eb23d1ebdd090b51590b51187ed6575c3e38445751ebdca863f66863f6587f09275c3e084457d1ebdc5863c448f7302844569),
      (96, 0x24aaf824aaf924aafa24aafb24aafc069c28069c27069c2c559c95559c9a559c96531c26531c25531c1f521e42521e3e521e3d259fa0259fa1259fa2559ccf559cd1559cd0521cca521cc3521cc25a4a7b5a503fa0b426a0b436a3f4f1a2d3e957e28fa0bea8a1f4f3a0beae9f62899e982f069d64069d88069d63069d66069d87069d8c559da0559db9559da2559dba559da12296b6531b1c531d86531b1b531b18531d85531d7f521e63521db7521e62521db5521e619e982e9d3ec89d421d504bc24fce384fce379b18897abdb09d34709c44e39b21cf7ab1e999ba8399bab64fce0c4fce0b4fce029ad3c99ad3c792e11e91dcfb91dcf798db5d99c16d75c47a75c3a47674417674c213f3ae99c1a375c4d175c3e61896be1f60f51f60f6),
      (96, 0x2592d12592d72592d5249a9f2592d22592d8249a96249a97249a98249a99249a9a2592cb2592cc2592cd2592c82592c92592caabc0971bbc3d1bbc3e1bbc381bbc391bbc3a1bbc401bbc3b1bbc411bbc3f1bbc3c1bbc42abc0981bbc4e1bbc4f1bbc491bbc4a1bbc4b1bbc511bbc4c1bbc521bbc501bbc4d1bbc5390b50c1bbc361bbc371bbc461bbc471bbc481bbc431bbc441bbc45a811cc259fb1259fb3259fb4259fb2259fb59598b9259fac259fadaa41faaa41fdaa41f9aa41fc18a0d7aa41fbaa41ff1bc200aa41feaa420118a0d6aa4200863f641bc1fe1bc1ff5bb18c24ab0024ab0124ab0224ab0324ab04259fae259faf259fb0a91f2aa81eaaa71f7ca696955b9d84a69698a6969c5b9d805b9d82a59d8da59d8f2296b7a4b8eb),
      (19, 0x249aa0249aa1249aa2249aa3249aa42592d92592da2592dbac9a8c2592d32592d42592ce2592cf249a9b249a9c249a9d2592d02592d6249a9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x88d9a00acff12e50002df5ea0acff55e16c22e507e7452f80ac6dfbb0c12bb0c13ba06f03e130b5dca6137c6b86064ef37c5f63e12395e1af75dca6261da826064f15f64055e1971b98a97b98aac0acae80acaeb5dc9e62dc9eeb8861a5e16c4b29b302c21d62c21d72c21d82c21d92c21db2c21da2ba75f2ba7b62ba7b72baa452baa472baa46b346f44fcbb64ec5de91db5cb7e759b43752b346f5b6c8094ec5dfb5d0d0b5d0cfb437513b93383b933b3b933a3b9339291ead291eae291eb0291eaf291eb1291eb2b2999c5dca7e5dca6f09e46eb34a02b297102826c25dca115dc9efb1e8da2826c05dc9d22826c1b1d3c5af2a1488d9a2b05436af2a1527e8b1b0543faf2a131f60f2ae4642ad46aead46bd5dca6e09e3eb5dc9ee09e904),
      (96, 0x2bc9d32bc9d42bcafb2bcafc2bcbea2bcb3378e1fe2bcbec2bcb35c56560c91d9b2bcbeb2bcb3474531cb349fe4fcbc64fcba73362f64fcbb5b1d3be91db5bbed9a33362f83362f71f60f37452fec88bab32895f328960328961328962328963c7c55731c54831c54931c54a31c54b31c54c90b513c6cf56844576863f67c5647b84457ec486cbc486ccc486cd863c4531c56931c56ab34a005dca0f61da29c366255dc9e5b1e8cd5dc9d0b1d3c088d9a188d99f78e22bc276d0c1f696c0f550bf1d721f60f474530074531e5dca0e5dc9cfb1d3a8bed4b9bd75892f529c863f5cbcd0f084457c863c2c87f3018445685e1af55dca7c5dca6361da816064f05f64045e1970b349ff5dca100ac9bb0ac9c05dc9e7b1e8d25dc9d12e49ed2e4ffe),
      (28, 0x2c188e2c188f2c18902c18912c18952c18962c18972c18922c18992c18942c18982c18932911d12911d52911d72911d62911d82911d9ca188bca188cca188d2911d22911d32911d42bc9712bcac361d839c5655f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xdd063bdd063cdd063ddd063edd063fdc05aedc05afdc05b0cd0dbccd0dbdcd0dbecd0dbfcd0dc0cd0e06cd0e07cd0e08cd0e09cd0e0adb0627db0628da05edd90d85d90d86d80d7f819f96819f99819f97819f9a819f98d79f62d79f63d69f3ad5927616aad816aad916aada819f8d819f8e819f91819f8f819f92819f90d5949cd59277d04601d4be98d3c9c9109788d2c5e31097891097a41097a5109773d11202d04600cf990ecb1915cd0dc1ceb01dcd2080ccefa510982ccb1afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xdf059ede058bde059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0167
