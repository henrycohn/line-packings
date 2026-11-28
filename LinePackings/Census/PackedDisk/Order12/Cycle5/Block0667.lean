module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0667

private def images : List Nat := [
  0x11429220eb55a73080a922968bcad20808542b69b4ef1180c83ab69a4ab1180c75a748a4ab1180cb52327a4aba094041a0e9dda5b1a004094c9d1e51100e53276aa4f11100c552369a4ef100c4532d54ce2f3424e0118b1a6b600086122555b5f1100c442a969c5ed9c4efad94d40804008c822a976be3391a004094cad9e5100c453276aa62f00900819cca4d651008683ab69a56d1290c011d13ceb702894122513bdb770082322548ddab3080a44af48bcad1180e942f54acad1100e532d54ccf11100c552f34c4ef008c822a556ddf130082822547ddab0114c119d14ceb700906232d55ce2f10086442d35d5af3004483ad34d56d0118a122513bef500900819cc9d565000c412a934c5ed0094801a0f2b6b300046232935c52f00086122135d5af0090a0118f3c6750080a44ab13bcad0080884aaf3b4ab3080a82254bbcad100c442a548dded6008271a12bd56990900819ccb55650205222a976bcf101a004094c9d1e500044332927c52b100c472212bd5ab3004473292bc52b00082619d0acd690309674d3138d75922823008c8baebac2c23008a7b269942c61008c4aa8f1510a0118f3c677942e61008c4aa8f85aa61008c4aa4f9a46baddcd81804a100ab49f069c691215201a0f2b6f56ac6fade5141804aac6d9de0f41804bc4ef9d14d40804042a23008a7b26902c6d9d60f4180450900611d0bd6674ac6dade0f9180484ae23008a7b2a9008ca232d47c66951012b51f069c699a46bbd5cd8180451012a5df069c69a09005118ebce277008684a88b35636100ab523279c6901142619d0bd669bac6d4d60f91804009005118eace2701012551f069c690246b9d5cd818040100aa49f069c69909005118eada273081075ab26aca96008674248a5d630389034ae91adb41181044af55b4af3080884af47b4ab1181475a714acad1180e85ab34acad3080ea5a706aca9500829220eadda73100c75a748a46b1101454af14bced02052552ed2bcf11100a952f14bced50900611d0ada6714910019cd2aeb60184e232d55cd3134a080094d2bef50114e11a134d6ed122405118eada27019c222a926de291009044ace5d5a71008854ad06d5e701182322127deab14a080114d3bef581a407118ab55231224a0118f3c6f584ac23008a7b2a944ac23008c8baab00904332927de2b042823008a7b269022461008e5b29185a461008c4aa8f042461008c4aa8f30808742b2bb4ab3080e65a70aaca91180e442b69acad1100a44af48bced12a8041a0e9dda510088542ce9d5a7009005118e9d2270184e51196acd3101142619d0ada69500829220eb55a7000825220e9d5a7,
  0x188263912bc2ab301c261152bd22900886521d48da6d0104c42a8e9de270104a339948da692014c408ce9c2b70104a332927de2901142a30d0b3a693008e50910acaed3004e51190ada6901182a2910b49e7008c472152bc2ad10088619d0ada6b0008261910aba6b01142638d2bc2a912980a20d0b49e501844439948da6b2018a309148c9f7019c4409569d22d20142a30d0b3a6920182a2910b49e7008c4a3150b49e90104a71992bd22900000408cc8b965142c04114c9d1e730812442f47b4ab1181465a327a4ab100cc22a934c5f730090122555b5f71298801a512bef52004c75a713a57501186122135d6efaa46b9ddcd8180400904332d47c66b3008e122135d5b71008833ad56cd7112280819cc9dd65019c412a934c6ed4081484aef3b4ab2004a332977c53344ae23008c8baab85aa23008a7b26944a861008e5b2d184a861008c4aacf942e23008a7b2a95101465a3279c69011429220eadda730090122555ddaf1009033ad26d5690118252250adde710088342d27d5ab942c23008a7b2a9011c2522926de275081444af13bcad20052652ef3c52b4081285aaf3b4ab2004c33ad48cd2b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xa494801968e0894590905fc0892720196a907140f0716a90208b006d4d205f5c70080d6040397019685033c000208ae0196a70196890080d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x274cb02394492c497e28e4eb11b69b11b69d2b09b92a4de829e67728e418274b0e25998226923d2599842596dd2405cd23949b22ca1b20bbfd21125420bbf21f12741e5abb1d0fe71c498011b04106d40e1bf3b31abe1a19507f0ff59318c6dc17996016e4b115463a12d12a148c5b12d17413eccb12b70f11b04411b04310e89c02091606d4d40ff5bc0402370403ae0403980e822b0d04d90c264a0b0268)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x3bdacd47a9143ab0513bd9a93bdac5462af3451f9c368918378f22378f643689c0368919448f5c448f873688b1448f5b438788338c55352934345cfd338c5a338c58425b481d108339e6213ab04a40d2f940d3181abdd219507e40d2f818c6df3aaa1341e0f215464212d12b148c6012d17513eccc12b7103ab04f3ab05040d33332095906d4d53f70fb3002633003bd3003b93e822c3d83f60c264d0b026d3c5ad11d313f3bdc8e3ab04639dad2388940378f21378f63368ae23688c8378f20368b04368ae33688c9338c52352933345cfe338c5932092506d4d331db833002433003b32e80b42f807f2e80b22d805f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x2394b92c497d11b69a2a4e0e4aefd34bc9d149a6c04bc9d2482ad901942f2c497b11b6992a4e124aefd22394c72a4e3a2c49ed49a6c122d3c5482ada01949122c6fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x6bdc8e52ad9d6a4e7f28eed2272d9e6a4d1c68688769644068691d2727cd67b78825a79425a79525a0de52ad66665adc654af3654b1220bd4a6527aa6527ee5449456493276368d162970261135660c94b5fe9535e1b065d82435004e15c036f5b04085a05545983675883dc57049b56013a4d9322531b005569161c14594da073540d9c531b2e52ad69518f550708b0070ad84c00d65004e04f80d64e05cf4d924d4c00d9088de6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4bc9e74bc9ef27170808c980532d9979e9ee08cfc80a13277df59208c6b569644208c5f40a124e7c8d3b7b89d37b89e87a85d052ad6879e9eb22e3b722e3bb78699622e8d222e8da52ad6a7754e27646af7646be6bdacd52b12c716cd6755ad3462af2128f6437ad4437ad7544adaa44ad6e44ad6d6f6ccc37b71052b12d339b34746f44339b0a4aecc3339b3a339b3f339b3d462af4339b36725126709b0940e79f6296bf6116c212d121716f445e1b0a5d82635004df5c03db5b040c3d84c173840b5883d83d84c80b02232e82412e823e2d80da724cb152b718716cf570ccb070ad9e708f8237ad4362944261144b6f6ccb37b70f52b12e339b316e6953339b066e53e0339b39339b3e6d82375004de5c03a32e82cc2e829e2e829c6c8d4f),
      (14, 0x7e6621532d9b79e9ef6f6f34271b092c766d68638369644568640827199367d1a425cae225cae34bc9e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x97926e94a93440e7cb9345ff9b61269ae4d499c64d98a91498a91698a9153894ab36942136942236948836948936940c32149b32144998af8c97944a02149102142f96c5d895120194a9338364ba9345fd9219f381190581190691940f8a8959190f54192d6887ccc2878f7f87ad9b194caf8cb6a087cca690eecb19312d194e838cb6a284dc8d90eecc194d208fa6c38e68988d301d19312c8bbdbb8cb6a48bbd5f8bbdb33696b03696e73696b136968a7f8916190f52192d6687ccc7190f81192d9d8bb1f28bb0e48bb1108bb1eb8a8925190f56192d6a87ccbc878f7d87ad9989ca6b88198b87cc9f86636819312e194e8485b69e84dc8a8365218119678298d6811968811aef7f8ad87f88b0190f55192d69809b2e7f8ac37f8ad67f88ae),
      (3, 0x3214c73214b99cd3b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xa009ac9f12719e85fa2f81039d0df5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xa1f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xa385bda29685a28ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xb845f2b39dafb39dbcb5198db7c5f5b691ffb51999b4c028b38d5db2998cb29998b1198cb0c605af45f5ae998dad11ffac1200ab0552aa4028a70d5da9f243a71dafa8c5f2a71dbca64605a51998a49999)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0667
