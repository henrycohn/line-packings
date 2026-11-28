module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0875

private def images : List Nat := [
  0x5580464453ab8c853804854576c8c833840231168d152a0a46012f04adaf7026c22ab138d370304ab54d12bd1271880121968cd5503846854976c90a70206122f269575b01c6122b06957312080339559c59612080332568bd5401102341576be5448ed55ba660119148eb75ba660119100984558d34d5d0010c2441955cdd6a3e7650a2023127bbe7450a20231271288033a568a59412880341969a5d4ab6768196023923a0880339534c5960104a64cd77d1105088033a934c59650880341954cdd6501023428d2be56120c0232169add500880339534c59448eeb6c2a6011d301942458919d58e99ed17aaa2011898beb650a6023127301c4656091aef201848854977c94c1020675d0b2b6540104aa44d76c90e808c0232d34add541840232568bd548184022a567b51410144659113be92908c0232154add700948a5c913cd8e408c023a555b6170184022a147b5120280464453ab8c80367581960239231408033114bbd5289ed34b2840094fa0880341935a5d63384022a14bb51212080339569c5945500464453b38c848ed38b2a4019cb01942450978cd8e128c023916ab61248eb38b2e4019cbab67781960239230104a654d78bd120104aa4cd77b5100304674c95bc10a7188012ad48a59323a16aa40b6c8c2251d69a40b6c0c25300474c55bc0c881880129d69a5956beb79196024123040d2b544d2bd0a7018455a7138d350114ca444fbc90610246835057de8a1010693d458de8c0104aa44cdbc90e008ceb4c898d18a0114cb4c517d106202ce9a5833c68a1200693d57ac08c231d69a40bac0c20184895c8f8d14c202caa45871a66e53004854577c8c82018ab4dc71a6b0bb60b1a64e200d40104ab4ccf6d1100120695dcb1a6ac5580474c556c0c803046854977c90a0280474c556c0c8011424498f3c69630048854977c94c100ceb54934c58a2004aa44d76c90e0004674c956c10a71216aa40b6c8c20104674d576c1140088cb55113bd521010aa5ccf2b6500088aa5cd14cd8e0080693d554c08c011d49a40b6c0c200142450913cd8e036af91960241230004aa4ccf2b5101214401a8c9c6cf0124811af05b6af0120811aee9aead011c6122d06aeb33388012192bd15191880121967c555a9ed19a9e40090d89d53bd1881008e339020120aa5e4d012f450a686be27adc0464cd17a848012cc50aa87c66748dd3add903008a7566c2012255a272026e65ab138d2b50a06012ee9a6adbb804654d38a84801ac8129ecace25129c401a706dea975a6c2012255227121c6012ec8ceab012f450a28935e73028a122f2695f1102ee342b2695692024812af489ded,
  0x15c80339534c5943544022a167b5125440465853ab8c804c46758956c10a225d4bcc0b6c0c205d42450913cd8ea9acc2026253e29129c6012ec8a6753414400aa86bed350acc202267566920277a39268356301af450a68695f112af2301e4826ad0128812aec99e2facc04658d17a848012ce30a68836ab0124811af0aadaf48d959d9ca200d02026a65a3548cef01206122f27b57548dcbada0c200d248dcbbd60c200d220234559f348cedb09c401ab06ad3324dd6aa40b6c0c2101b4349f74acb10122c55a6f38d35101a8349f6aacb100aac33a775953158dd74d60c200d2502ac23a7748cf1b8dcb4d60c200d2b026a2323548cef00dcb4d60c200d23ce91b29e40090d1ae154ddd23008c0126e65ab138d2b1ae09addd23008cb3a6c201225522700aee342b269569012b033af348d6d3d6d19a9e40090d02a6e232b138d370390234255595b70518455a2f38d33012f030aa893dab339020124a8de8d58e0dbd64e200c8039023428b2b6566caf4409e022a2768e175d64e200c81aea9bba6601191128c0232134d5d75440464c55bb8c8130c0239155de1234880121967c55532080129d68cd95aba6c2012255a270394464ec919e34742ac2012255a67341420128c4cecf1218401ace5d67101aac23a7758d3154c04754576c0c805dd0aa4833cd8a0544685c8d7c90a9bacc201225522703a6c201225522704c46754976c10a13c0695d554c08cb198400aaa7c66905142458913cd8e8a2ef50a60232a704c4aa5ccf2b5109b2ca20222451e734080121947d9535098401aceaa67114080339554cd96a024811af0595af6de7581960239237188012194bc5536188012292bbd519010233a15595b7a188012192bbd51a1942012cc4ce2fb1880121947c55333040229d4bc91079e978aa440090d79ed19aa840090d1388033114bc9500504664493b390a0584674c956c10a3304022a167d1121500693d574c08c61880122d47c553]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x180a0b17ace2178e9a1688e01495941020b51515d914959c13b82d12c4fd12c5041142241142251142261015940fdeb30e697307622e0de2730873d007628e0cc4a90ab1ce0653ed0be37c04d03d0abd9309d9b00873cf0761430653e605e37a04d0a803cfeb02e8c5012a7e004a11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x2adf903a6403298d5833629332e4ee31c72b39c02e38f2453746063616a7357209344e932adf94298d592edd6133629032e4e631d04032e4e131ca7f30cd7e2fe2902edd632d77b62c53eb2c69812b6ccf2adf93298d572990d628852d27c9c926c5e325127524460123808f22efa521982c201afa1f59901e96e31d046e1c849a1b84511a8551190407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6ae7b26b676a6ae7c16b52c46ae7bb3eeb203eeb2169297c4d3be333611a6749cb4bd0064bcff649d4b748d3a146e7ce6853db438af7674af56727ad3eeb22665ade65bd63648dc14d3be4438e1b6303ab62ecc3438af833614432e4e531d0aa61dcfd606d012c53e4438aea5f6f445eeccc56b04f438af933612632e4d45dc64d5ca93446e7cb5b45ff574d205aa6c359689858301d57312d574e8356b6a255dc8d54eecc5302235283d85184c8500ac7438e1e4fedd24feb143eeddc3fef6d4e67563bc8544d3be53361194d26503360fa42e2f932e4cf4a28a74c50074bcff749df164a2eea49d99b48d3b646e7cf47338e46e7d04561204453d6438af2438aec42e2fa41f23940e4a93bc8573eeddd3fef353ef0fe3df3893cf35f3bc856),
      (23, 0x754f4e72b1324c4e904c31e14c4d317408f94c4cba73ad62738f4c4bd0434d264e72ae7071b3466d63ec4bd04264a0804d264f709c796f145b6ae7d36e63f26d63ed6c4540)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x8ea1dc8219518fe7b48d91da7fd03c7fd0243fdf5d7d64af8fe7bd8ea1dd8ebad177324977324877324a8d9eb48c9f1b8b9eb386b4517b9e608a73a079b47389a1de88123686b44e80989a87a15f87a15e86b45087a15d86b44f86b44d85073c438af384862f838ae9788d568219528226517b9e618162898162173df3877b9e5e40e4aa80989b80a1e07fd03d7bbeac7fd0257bb4347b9e637ee28f3fdf423fdf7b7d64b07bb4337b9e627cf4f33df38a3df38b7b9e5f7a612279b47479beca79c21e7616c6788d55771da17616c7771da0771da27616c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x8219539398d07fd03e7fd02692514a914e25909c36909c34909c35909b28838ae8909d96909b2a909d94909d95909b29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x1491e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0xb02e4ca6e9b2a5e3c5af5f08af5f11914da0aeafbc914e2aad354f9397ffa9d049a9d048ac6eaaabba278226b6a5e420a5e421aaaf138226be949d17a9d04b949d14a8e8ee949d15a7b9eca6ebf3a6ee3ba5e3c6a433c2a3eedba26e0104b24ea26b4ca1289ba0697c9fdf929fdf919fdf969fdf959e5e5f9e5cec9d90d99960fd9ce37e9b848f9a8afc9a8afb9960f6949a9f98ef49949a9297dcf7949a9d9674c2949a9e9553cf949a91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xa7b9eab5c517bcc35abbe22fbbe241a26e00a3f1c6ba90c3b9e0fea26b4ba3f1c7b8e37ba3eedcb74c05b6ca7ab5c3f0b4bea6a3f1c5b3c7adb29f83b14e95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0xc151d9c151dbc151cec13a9baeafbaad2b1bc13a2ac13a27be3a2b8226adc13a13c13a07aaaeb18226afad2e3ead2e43a6ee09c060a9a5e8e4a433c5bf395ebe3a73be3aaebe3a759d90e6be3aadbe3a74bd031094b52e9a8b2694ab0494aaff94ab0294ab0394aafe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xb5c511bcc357c5e238a3f3b6c48bb5b9e0fbc3e0b5b8e853c20bbe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x914e299397fea9d0b38226bca9d0b6a8e8ef9fdfe4c76cea9fdfe79e5ddec76ceb9a8b279960f5c6e61e97dcfb9674419553ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 6 38 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xa12eabcecd2fcd0c80c80cf7cc1136cb2fc1ca3727c93833c81c8203e3b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xcf0ae3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xd7ca0bd6aa0dd068b4d54fd0d464b1d3d3d4d2e0f2d068b1d159a2d06937)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xde4a0bdd2a0ddccfd0d8e8b4d8e937db8ae39960f2dae4b1d9d9a2d8e8b19553d4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0875
