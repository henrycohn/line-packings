module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2464

private def images : List Nat := [
  0x44556100a448ceabc169204a230d0122c40198e9c68a012a811a0e5b6f2012c8119cc9aeb0122840198eb464a122860118a8cece33a420114ca5e08a58536100a440cea5c536100a440ce102ee342a869573a5c0d9204a238d0954168204a230ce342801224d7d944142a033acb4cd84a02e811a0e595b212a60232d14d5c634ac01228d7c54450ac4019d0aa66cab0577100a448d0012e6122126aeaebd00d9204a238d000aea2225069df4002a811a0e595b21228022a4fbc586012c6121d0aae6c81a820114cb3e489d0566100a440ce122c022a8f8cd8601a820114c8be480022c22a6f38d3504c556100a440ce002a6122126956e01282442cd9adc600aa4442f369dea012a2342cb6be48012a2442cd5cdc6a4c566100a440cebcc546100a440ceacc566100a440ce012a244acf6ae06b4c546100a440ce012a233ad35b60804c546100a440ce000536100a440ce012c233a8b9b608a4c168204a230ceb4c148204a230ceacc168204a230ce9d4168204a230ce04c148204a230ce20282442cd9adc68a85661014448cea28179204c238d03328201151b3e48a285661012440ce0285461012440cea39834cee022a2733a0a20055bb512bc660232834adc6b39834ce8022a27a3c179204a230d095c158204a230ce0309671854549109c6a0232c34adc6bbe2022a834cd867d0179204a230d0a3e2022ac34cd86a4660232c34adc6ab9834cec022a277c66022ac34d5868cea0232c34adc633282011517de48045e4552e33b6486d0179204a238d054660232c34d5c603e2022a834cd86039834ce8022a2713a84019898de4a04662332c55d5c804ea233ac55b608ac8168204a230ce950178204a230cebc8158204a230ce048158204a230ce5445661014448ce1390c300978495460dd74d60a200d21414e3009245196bc9e022a834c586a49e022ac34c586bca20232834adc6a4a20232c34adc6a4d834c6e0229e7b4d834c680229e781a801224dbbd4461a8201151bbe48331c400913b560a1290c200d584dd61214e30091a4d96a3d478de60231233398810091b515261a8810091bbd52331ca20055b4112955477de202312305c94618525410eb324022a877c1028aa60232c34d5c680a8033acb9a58463a8022ac78c902ac986859c34a8805505661012440ce201503091463e561d1898de603396513a80332c99c5447090c3009794554a090c3009683d52a49477de20231230114e408d7945940090c3009583d521b1c99daa0341659a85661014440ce15a40332898bd4415a4033a8b8a584ba85461012440ceb520022a477b502a5a0022a477b5020520022a477b502,
  0x50a4fb2280341a56285671014448d01220c200d492dd79a680232c78bd4202ea2342c56be489a6a023ac35b6060566a2323748cef8a85561016448ceb0a0da22403396503ae811a15595b203aa2342f3595a8332c2011538be88052e61224f6957004aa6122176956e342801224dbbd446468022ac77c90212ac6011919a6ae91988100907595440a0da4ae03396564e8022ac78bd02a4582459479b8801214e30092a4596341ca10092aa5966285571016448d0b285361014440ce341d4408179b08a1290e200d4936163410c2005793d545585361014440ce008d5611ca44a1733a0a20056ab51240a0dbd240339651220c200d492dd640a0dbcaa0339655090fbd240341a5740d6610159204a01a15611c244aeb3424a2004ebb5149c68022ac77b5021566033acb4c58414ea0232d14adc6aadc695e034b08040a4fb2a80341a51215681812a308e0309571856549100285361014440ce00a0da22403396514e80332c98bd4414e8033acb8a584bc64022a877b502b464022a877b5020464022a877b50200953b388645191201d3b2982342a901851b308e4495401055b38cc54910018978204e6515250813bd1883408e011578184e65112011d2408ca65617201567184ca4910201578184e65112980977184c55110700978184c55112a80977184c54910b00957184c54910a00967184c54910000957184c54910a80967184c5491001053b30d45410e122e4019d05d66c012c811a0e9aead9dc556100a440ce00aec22a9279e29146a0232d34adc614ae4019d05a6ac0500d9204a238d08d8556100a448ce8d80da204a238d2b50536100a440cea580d9204a238d0012e811a0eaadb2122c60118a8ceae48dcbbd60c200d22027455a2c48cef00aac33a7759531bc4556100a448ceac4576100a448ce0522455a6f38d2cb440da204a238d2b44556100a448ceac4566100a448ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x64bc8070c0a064bc9064bca0506bb044533034aa4021f1c011f4f000185)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xf2d400c8c3a0e06ca0c8c3c0b87160d0c080c8c3d0b87150a1f9c0985cd08805c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x13473f102702123e95102703104aa810270411420b102705)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x15179814a0ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x268636228dba218dc0228db9218dbf218dbe228db8218dbd218dbc2685ec2685ed258626258628258627248d7e248d7f238d84238d86238d85228e05218e0a228e04218e09218e08228e03218e07218e061892562099151f190e1cc6001e92021517721517731517a31517a51517a4189265151789151788123e981892751d45e31049c91cc6011a149c1a12771892741b2ada1b2ad91b2ad81a12761913f0171f90171f85171f92171f8f18925a171f91171f8e171f8d021f39021f3a011f61011f63011f62171f89171f98171f8b171f9a171f97171f8a171f99171f961605bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x2a36ed298760283f2a27b0e3151f82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0x3e87d63b8e763d9bd93d9bd23d9bd13d9bcf398cad3890fe3d9bd434b1b60628373c8b6c3490b23c8b493490a83a90213a90203c89853b8e7b3a90a63a90a52d973f2c93c12d973b2d973c2c9397398cab3890fd2c939934b0ce06281d35bc7834b0dc3724d906280b06280a06280906280036099506280e06280106280235bc7906281006280f06280d34b1b834b1db06281e06280c33806a3280a13107113085e92f89962e93a22e939d2e939c2d97432c93c62c93c72c93ba2d973e2d973d2c93bb2b80e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x3c883b4008784008b93fb079)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (83, 0x3e8aba3e8b093e87d43e87d53c883d3c883f3c883e3c8a2b3c8a2d3c8a2c468e4b448e4c468e4c438e54438e53468e4a438e52438e511a149a46ac7844ac7946ac7943ac7e43ac7d45a50643ac7c43ac7b3ab07a448e31448e323b8e3e3b8e403b8e3f44ac6144ac623bac673bac693bac683c8a2e438e4e43ac7a3a8f923a90083c8a323b8e663a90533a909c429bda429bd7429bcd429bd3429bce3a90223c8a343b8e813a90a7429bd5429bcb429bcc3a9068429bd01024973c8b9134906f1024ae3c8b923490bc3a8f8c3a90063c8a2f3b8e653a90523a909b4193c341939a4193954193984193963fb0633f90503fb05f3fb0583fb057)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 0, 7, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x4b36bf34a87e4abce234a900062a1c062a1b4925044826dc4826dd4826de38b6bf3abce210290045a5043ba6de3ba6dd3faa1c3ba6dc3faa1b10287e2f89094826c90326c444a6c43ba6c9400909470230)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x5c8e9f5a27255589095b14795a272759271d5a272359271b5a26c95926c45827d55827d35b090554022d54023d54023b5402305827d65827da5827d45827d956271e5827705a27245a272659271c58276f54023c570e9e5626c555947d54022e54022f53002552870d4f92ef4f92f04f92ed4f92f14f92ee4f92f34f92f44f92f25192dd4e93014f92e35092dc4f92e24e93024d80d24c070f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x781ed46b15eb5092de74bd7574bd767726fb74bd777626f574bd7174bd7275252b74bd6c7396a17396a27393327396a373933335bce272a51735bcf235bcf76c43986c439971306070af0070aeff6fa9006d31776eb5d935bcf535bcf335bcf86d30f36c439a6c439b6b09dc6abcdd6989a168828f2e967e67871a6605d92e96782e96792e967a2e967b64273764273865250c64273164273265225b6426dc6426dd6525046426d56426d76426d86427396427336426de64273464273664273565225c6426d96426db6426da5827dc5827db582a62582a61582a60582a5f6387fe582a1c582a1b582a19582a18582a1a6201c561814060025f5f00e54e92f74e92f84e92f94e92fa4e92fb4e92e54e92e44e92e64e92e75e06805d868a4d80d1),
      (6, 0x7d07f57cacd17c8e867b88bd7a068d799eb2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x8aaf8882c13a89ade27e9ac982c18082c1818136e4883f548735d282c17a82c17782c17882c17b8136e08136e582c17282c1738136df8136b08536a8860ba47e9ad27e9acb7e9aca7130528037388037366fa87e8037378036a98036ae7f030b7e9acf7e9ad97e9ad87e9ace7e9acc7e9acd8136cb8136c78536c082c12f8136ca8136c682c12982c12a8136c87e9aae7e9ab07e9aaf8036c18438ab8438ac8136c57e9aad80374083a69d7e9ab282c16f82c12d8136d18036ba80373d80373b8036bf80373c8036bb8036be7f030c7e9ab1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (94, 0x9523f082c13f82c13582c13c82c13682c13e82c13382c13482c13894a24374bcda74bcd574bcd874bcd68136b98136b88136b2932a16932a1792a4ce82c1838136eb82c17d82c17e8136e782c1768136e682c17574bd747626f674bd6e74bd6f7626e78dc1408dc13b8dc1398dc1378dc13d6c43958bbe9c6abcdc8bbe998bbe9a6abcd76abcd96c439135bcf135bcf035bcfa35bcff91b6bf35bd0335bcf635bcf435bcf96c43926c438f6c43906abcde8bbe9b9037a26abcdb8f83332e967d2e967c8dc1828e36dd8dc17c8dc1798e36de8e36dc8dc1748e36db8dc17f82c1308136cc82c12b82c12c8136c982c17082c12e8136d28bbe228bbeab6abd738c27008bbe1f8bbea98bbe208bbeaa6abd6d8c26fc6abd708bbe21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 0, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 0, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x9f0b079e30e59e4e4c9c0cfa9d0ba49d0ba59c0cfd97090a9b09539b09549a090f9908ab97090597091d97091b97090997091c9709069709089800809708b3967587)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xc23b35c23b38a93b53a0ac30a93b58a93b56a93b54a93b57a93b5545a52345a525459fe6bb2e05c16889c0e910bb2833bf4c1abe6527bc99b6bda4ecbd9fcfbc9b54bc99b7b9e2e2bb2836ba98f4b9e2eda92385a92381459fd7a92384a92387a92383a92380a92386a92382b53f35b53f34b6ab51b8eb51b6ab85b7695bb6ab39b534f7064bdb062a36b42a36062a35064bde062a39064bdf062a3ab3aa1cb3aa1b064bdd062a38064be1062a3c064bdc062a37064be0062a3bb272ffb0d4ceaf0957ae03bcae0261b1e5c6b0d4cfaf0956ae03bbad8146ac0855ac0854ab453c482709034aab032708aa2339a923e0400913a801f0a801efa7e51ea6660ca5c5f3a446baa375bfa270eea13d30a0ce1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xbf4c20c6ce8bc6b1dcbf2ac0c999bfc6ce8ec6b1dfc99b5fc8433bc7c33ac6b1da1028ffc56a92c45bfac45c0cc443cdc443eac34c08c32a81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xd2b172d2b16fd2ada5d39dc8d2af05d2af01d1a203d1a2046e9c936e9c92cc1e41cc1e3f064be3062a40064be2062a3fcc33b9062a3dd02f9f062a3ecf1bb4cf1bb3ce1384ce1383cd946fcd946ecc1e31cc1e2f484aaf48270fcbae63482710ab1ecbab1ecaca1ca3062a74ca1ca4062a73ca1ca5032742)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xd438dcd438db4b3744d538d1d438c6d538a3d39cb0cc2444cc2442d438ddd451b3d438c1d438e3d438e2b53659)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0x4b3746d6daf5102609b8eb3dda5af510287d4abd9ec45bd4c443a8c45bd3dbc10cda5ae24abd0f4b3747b8eb3fc45bf7c443c9c45bf6c443c8b8eb39da5aeeda5afc4abd274abdab4b373d4b3738d2af00062a62062a6149250c4827374827384827394abcfa104b4910290145a503d932ead8686f104bde104b29102a3910287fd78e9f48272703271dd6e7deb0d32f40091d47023d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2464
