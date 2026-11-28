module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0185

private def images : List Nat := [
  0x100867226d82892531c04c0c20184c9122f52046042486bd44308109b969611402091279e2c11808929f161006139849c5483324013945440107184444d4c619c024d235c14404a027b5060284471a6d822517a84d019055100c90a2f4180402a027b50610088929e78b04032a48795b0710128196d408023114c8a66e12a40321a57c0002090a79e2c100c8941a55b840440c47498a300487127162840339048494c1008a41a1373000119848bd480104662a2f92004129868cdc87120c502681198474d408a04610110311d36284051a049a5cc0104c92a277a0c0809449a58e008867226d828480424a79d841280893227710062090e92e0c129002320774880638c28490a010c2532299b80412a4c8a5c66115270130308403410493d4c3398014145448c013a448a58a100c88126f53004531c04c0c2000467122962840222069adcc300507126962840229069360e0114233209748002090682dcc038068316349006811829bd480094471a6d82080731428c9060184463a6b82004119cc9a62a01202329c96480e032065950212900249c7640046090a79e32008c45224d83802500c8695f0409c02418754800111868adc820182429e78c880130c874e0a3080871271628403110e92e0c1180e41212530c2039848c9481100a41a13730045091069df21180c71270428403110c82dd21180e8126d4284402a069b50e74112688ab301d3641062a84050082431e78c844022069adcc008c4531e98c8c013a08595b200082429a77c0041198893d500104851a51639cc3009048d729b910688ab3020e449a22acc003910688ab30048500d0695f2011c61311154c4a4009071d9201980139454404a0224489d8e82152788ad300487009061d522014c70a7032006111889add00104672a296480202a066950e20142341c9649d0649062a84000082329c96426e641062a84093990418aa1000e641062a8400104a91a2963800111468a58e0010e688ab30004129869a5d02014233209748001008861d4e00008688ab30000031062a840008d12311253c023488c4414f9b203724c022804141464498e0000362cc02240000d893008a010468b12f92804121ea3c64c,
  0x23a0c50268118402426869dea10090921a77a806809449a58e610134b86b819c4031301ae4671a00231235c893731408a04680086939634b0cc23a005c9020094681269730046090692e0e031c450228118040312e1ae0644152788ad3008c549c04c0c23004c9b9255c00613a644c58a308105b8a99b046041a82be4a241526012e30844029e83b65050082441a77c98a249c04c0c23326013945441c021a0c58d3344950788ad3020a249804b8c250900241c76480a241804b8c21008a821b3719c0232065c9020008c7197040982011ca3c64800804628ef82040341047c94c030044b86b81804119cc4c64a0088c32173740041198a4be5012004540ed9384033a046c90a3008e809b242840231467c9101008a919b043840229066ce0e100888197373002019a82be0a50804620ef94002011483b60e010ce60a3252004119ca4c5920008a6012e3088062a427c1062300a8cce34b88063a065c902748c0231235c08a931c04c0c26100e4c8678a9840393319e2a1008a921ed818d26004e51510700928196d40852500c8695f08008e9196d4080023a065b502141c022187549c40412c19e6a018446392b9c00e6004651510100c8929f1610c463a005c9020298480a6f3200e8184444d4c0014470a2d32000311828bd480104e9b1278a840419c49c58a50980321e58c806209106ae4e2018680a6f428806090692e0e0104c9b92b8184a600c87963200900229c764004731408a046008c462a2f92248541e22b4c0008867216d84840342446bd0a1008a919ed440024288664dd010088919ab83802411869add0008c4521ed9410a64a222bcc0512126012e30a04549804b8c2638c024d235c004541804b8c214100339656ca0e649062a840038c0231235c24c241c04acc2719801414544804332428bd4802150788ad30000639062a8400184e6123252006132447c1481180e821b251144032427c106]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7400 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x44e8804bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7401 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0xf84781708b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7402 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7403 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x496940b1e68125b5824308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7404 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xf03a01e0738340a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7405 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7406 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2584604708e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7407 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x220f9a441f38883e91107cc220fa2441f5c883e79107d0220fa619535c92b5d07ca19230f6642c5e8883e51107b4220f9642c5ec8294d8fdd671e40da36a4dc7594c8e629e1b5272341f2866f1d0c5a221734002ccbf054088858fbb14ace626c3d04ab3508d66810e5141f06643b88486b09d0c86f2160ba42c59f853095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7408 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x1941122d0f86630348c004a9687be2d0f7a5a1efcb43de1687bb2d0f825a1f00b43e117c1992bb6f8573eccb8d041687b02d0f5e5a1ec4b43d716566c2b9f744fc3cca604a15022229812c5152589f87a9107d52595164c08b49612206b09c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7409 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7410 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x1c4bf637139e630354d82951ac9cf3401aa662740985fb12c9d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7411 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7412 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7413 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x1044a38fdd661a074a3aca78683e82072fd0b1f84166e10fd03a1f42d83d5e0879c940ec3e11d7314399678730b942c178058b49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7414 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x2d536c6148eab06a7980e86301d3255b536c074d580e9baf8c3c5d17a0bcada96e53d2e8bd35d17b4ba2f5d731f6adc9c05aa6e8b3b43960d1daba5d756d4a0ab6a7d525ee2a4be25497cca92f8144b46a48fbe53b6eea76de14a61ea896b84a294aa06820683e027c9a04c14de9dcccd35987260bf24b47887d2cccf44dd252a1d49168890d1c91d97fa32bad45d43e88a9450ed24211aba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7415 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7416 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x6315f0c07595a05f6b18b0767345ca76ded9a4e63289c864622ac60af87eeb2b15a2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7417 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7418 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0xf6520dfadbcbce3dd7d0444fa1409eca423e454f7b2902f65201eadc3bce3e6780b94e2add5c55b53b967876c91ce28e6dd6b43ba1a006e4748e867edcf1eeb96ec171470ae0cc39bef23b723c26dd384d909e1af035a482df6ae66ad5c8d9a4291348523)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7419 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x20c12241008b818a17006b2200d603fc234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7420 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7421 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7422 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x1103a2220746440ea0881d09103a722075c440e90881d29103a98881d70e5a9892b65431c6641128a3f74d86d0328d03a11b40cc3aca686d0368d07cc19bc8833791e159bf8a81100b1f68295a308588f0956763e85ae2359d0439489e724f3b0f7821ca483584a9ccb3a3985c8160b842c5984270b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7423 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7424 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0x1304a8a3e4a147c9438f928b1f251a3e4a0cbcacd9793ba235a5846b4a88d6948f9290295b954e59829cb2e539670a72cf94e59d29cb3153965ea72cb54e599a9cb3c9686f2a25b2641663c6d69d9557112a8f114e7da29cfb2539f6ea73ee54e7dc4556b68aad6f2950de15927c2b2518ce366a73ecc683ddc88abd8aad7526463e4c2e52772354ee46c21ca862ab65494cd312ad3a7d2cc64457f4556a68aad92922cb84395108729f10e54021ca684394e08729b5385c2a70b9d4e17229c2e05385cb20974a412ebc7c115538ac91d04422ab6b46d69a8ce1eb170e8a2ab66c4f29b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7425 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7426 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0x10e5b598523b502403603a1ac074cd80e9a301d36603a70be30d28d525af2b75a221d33c720278f01d1aa4e5cc7dd4452ba872e94f3040a047dcae97495b5272ade039dd4ab3f715e79500ceea53512d18923edd4edbfa896b794a93aa76df0683dec88c0792a1be9dccd13b99ac94c4357598e7d2ce244621ce6cc749167136d1fa69994232bae45d44a88a94e65512aaea01)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7427 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2089461fba70340e8c7594e0d07cea5e848163ee4fd0361f42da55de6879c944ec3dfd2343439967c730b9c2c173858b3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7428 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7429 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x547040a7da1d4d91da2e1d1c4f29c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7430 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 8 254 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x5d1ab6ba35757372fae3500dcdcc0b8d739716a7ee2f01dbd694b6b70b6d6e1ed4e1fda1cbeb4397b66be26c8b4b57e3eeb1b4635f8fb6c295157e403ad0faf5894d1171f357731bad075d5893a2aee0145c3a8aa654513ca82a6a5554d4b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7431 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7432 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x11f25123e4a3e4c88ec8131b8e231f1c46329cb49539688a72d154e5a029cb465396838d0ab71750ee22bafc3348aa73f094e7df29cfbf8aad718440ce159284671b4c1053a9dc8e30393208729e10e53aa70bc14e17629c2edbf26e97e4dbe3e08b29c565bf26d9155b5e3387b4556cebe633a440eb2f4e350fdd35bc38bc295a36ef84a4270b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7433 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x2adc7c603accd02f5156e4029db844936ef992f8652a44277337cbe5ff94715c7ee9b859b78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7434 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7435 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x650be4ca17cd944228025f1804bdac711236d6e1b45783685a3bd0b475a16a79171f0e7f312ce5a1d9cb4369b23ae6b424)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7436 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7437 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7438 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x38494d6dc93fe09f75bf14f378a52ee853ddca93bb950dcb2b4d6cc948db8225b430f36861a6cc941d885a9b10b6b6216bec42d3d885b1ae5a3b58e86eaa06c75acedaa81cf58e866aa07475acd45a0e7b5208616567c2cacfc5959f4b2b3f96567bd32534595a18b2b43e970f32cad1e595a392416a13f1b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7439 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x3ad66c6e2910dc5277a6b5beb967eef4900eb59fbaeeb3f5dd64eac91ddd2f53aeeb3721c7ced9869d774e3aee9a75dd36ebba67d9900faee86f56476e9adadd06d9b9d23b73a475d72cfbce92039b819bad67dd75d45ca8e6f9179a35e06c4905b536c9478d97ff17328)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0185
