module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0125

private def images : List Nat := [
  0x122165100e33292901447de8c8a467928048204c33ad5548048204c33ad5548486101033ad4928048204c33ab7550049204e342ed2028a8b2d279c6948d96acdca200d020196a2a3348cef95d027d1402322720236a299348cef95c048204c33aab99d95b454e20048a28486101033af34b8809d58255a2733ad3100896468a0091271a1769575a28807de42441a7b28807d242441a74b0808cec2551e783aa9011879d942909568180c239359b0804d5c685d639b0804c6c2551e7ab8804cd8255a27ba8807d242441a7332d31009153e888b0804cec675563b004aac0d243cad04ab73090f69570ba8807d642441a7bc9027d1402322771a572004d4522a1b6545de083008e8a8807da82449a79b0808d942451e761a1720052451ea4b8809d98255227919d64080c22a34052f112a47795a8b30804c682549e7b38804cd825522734a8d0090fb45444d4808cd82559e7bd0804c582549e700a1671915695734d8808cd82551e79d8804c582551e750a17200d574d2c901d6408d482cada01d6408d382cadb50804c582549e748e9164ecf5100658eb375d3161006bb0808d142449e7ab804bc0ca1224d1a5d5b4d903008a341d51008964eca64ea9011c35de063399510093546c814aed01a0baa5c4359931009153e88980c2ad9c8834ab052573090f6957004a17309156956e1ae174d5d23008c0523722a6f38d2c75669011878d9426284871012342f5550486101033af303a765119548cf18a8486101233af503aab11a056de48159103008f54a8c33a172004d44a8a12212200cb75eac89e4f55a8d4080489e8f54ecd40804028486101033ab3339931009155a8812154300966466e550486101033ad388e69652cb7180403af311a15595a8a28049204e342edb28486101033ab3b9e4f5468d408040308a71852442f5011f7a2a2d38d3300a76619d5595317d0049204c342eb8d8807d142449a7142ab019c99d984950048204c33aebbc8048204c33aab048048204c33aabbd0807c942441a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (58, 0x520ef8908e40d3a7c1a74cc34e96869d281117fc162c701cc078295b90730080e601414ad30295a70730180a566c3835880874e010e9e1a74ec34e97869d2a0d3a4a162c6c34e9d069d3d0d3a7e1a74c434e96069d2e0d3a4e1a74a42c58e858b1e0730200a56cc1cc03039807052b40103dac1cc0703980d052b6e0a56d81cc008398000730060e600814ad10295a4052b460e602c1cc0502959a03022a021d44043a8008752)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x326f4c9daaace2da00f28ae197b9e2d2c64593fe26e9e138b67a3ca1bc65ee6a5333838b6843ca2e065ee98b4b1b164ffc915a7065f0c1c5b09197c24716c3065f099c5b11197c2a368f7c6d1eea328224497b2892f6909141a01ed832a33264dde8ca8cb1937773f6b7c7ed754fda4f9eb4a316960e2c9f105a5820b27c13ad3a4688c68d1d749c5b4e3652c868ebc465ee719379b326f3c64de58c9bcc993795326f3a64de4cc9bcf993797311cf63a394065e860b27e11d1cc032f4247472e0cbd0a164fbe50ee087947c9787281e51623a39b865e858cbd91164fce5a97d4a9976943b9328772a50ee50795198e8dfd1e50e84cfba899f7589092c240492446034850778f28ba1d1c7236edf065ec90b27e8),
      (2, 0xc9bd2a88cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 8 183 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x9b9712915a4d22b48cbd72298e41c7167d65eb91ca71f838b3f1271c7246a9d48d52e8f1215043cd2087bac6282c6d7c61159104eb2274563b688cebf0c8865091964288ab821e66f29a4dded8319515581868cffbe34ca8a91fb5863f6b0e7ed6a5f45d3bd90e77b21bef2a149decf60b49df7478c4e58c245a4edb8c6416fa83e688ce0d11911a3b0a718c7268ebd9bea0e37d41a3475c4df5061b602835cc24608eeca536854a6d2294da2529b4aa536994a6d3b1c6f2638de0c71bbda630eb3455a010ef6021df0043bf32cb4d529b50a536a58e37880877d604406ba8cc575198058b285f4434ba8cbd6e30f9a3afb5b8c3ca538c0794382c0bf9567270ace4e959c9ca1232d55189ca538c4d11941b2966),
      (74, 0x9a1609342c2b77ad05107dad50695941e32685784d0af49a15f1342bf2685805a97ceca0e3d82018ae1ed7587dc2acad4d59593ab2b29565670043a6d4c387a652cb186711b60294dcaa0a5b54c94e04ce2d1ebc99e177b1d42d294a2b2199d644d8ac86131c83ceb2259c5a37a2c5c89dc2b62b1d24a71ee38d98c7168ea05abc4c6f74169444e8fe56538f68b4a48938e492354f24e38dc8d53991aa5f2354b5d1fc448d53816948ce31901bea0f38c6386fa836df5066824784f890f821e613a255208799410f72821ee93a254e08798c10f73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x17e522af4970dd2721b92983749b1ee9371dc9667b92cc77259b2e4a615c9662)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x2c0839bf284b749c7ee4a585d26c6ba4dc580544700a8ce01517c02a4d805482e4a58dc961c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 1, 1, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 5, 2, 0, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x610669)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 5, 5, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 5, 5, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 5, 2, 0, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0125
