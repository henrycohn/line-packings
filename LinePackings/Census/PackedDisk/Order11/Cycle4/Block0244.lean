module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0244

private def images : List Nat := [
  0x4b718082323598a2c3010453e4f1b131a1d4400a486180472a15942840090b69df245480129af3c54c14e04020cfa80869d142821af010d56285243e20312b24098a8be9099006735634d5c90119319e2a1290e200d2836a460133a384682e754808c88cef500449d1c65322900895838ca64d2403248129d489c062560813152780868d1427224d302145090e934a2022ae3415269542a38c024991480869b1428228f1214f9180c242b54ba279b1640080625102539938894881006a49ed79daa9c6854080402a6e6511138d636c269a95e6044ef626742a840ac264019cd58d3033942012ac4cc041468c519127900cac0ce54d23a4dcb1a60c200ca132060128e9a450580cea953364869651f12acc078d2ca46655981233102012aa8bc48a1804535f19bced54ab02a04078d2c956255980f3b551ac8a8100487288035593880ed545f22a04013a8a200d3626228394401aac4ce234b1f59956600a0861804929f548d6e8cea569812854801216d3be634b1f1a95660006963e332acc000d6e8a66569802448c0229b47c452a1804535e989a506a84071135100959214e644e2aac0674ca98b01099006735634c293200485b4ef011538185443da0129c60124c8a4403564a43a0d28806ac9106396510093a410c53cec20133a384682c02451845424f38046a288c83a6934a0d4080e22aa02320811a8e9ac04540c24524f68046ac944732290115371854441a050a2c2010674c4aa180463e29999d051002921b51220c200d572e749a404644677a84a640c0251c998a15200ce6ad3333262011498be80954c2441ed2acd26804aa15f14c5429b080419d50522233a69595a074c468552b2b412791548b4e34c04a71804a326903a646522b48ce07554464e0919cd0928801510d79804aca0e53123332a2011499c5f450a2c2010674d868100242e557c0cc408049aa8f1390c3009054aa0a122c3094874e12a900673563481849c0c2521f53398810093546ab1a64f6d4f0201634c1b599dc4019cc40804aaa7144a840094d79e2683942012ac4cea37b13191d440247172e743b08088dec4ce875100403232550ce48c0234d8472215580d0ab08e44963550516100833a759b9634c1840198a14dc4020d0a890a71804a3233030937184a442b3012ae30948835c025606129126d0049b8c25220d980958184a43da001270309487b68024e061290f680049b8c25220d,
  0x402a06122927b671ab4ef52480138486180492a91700903090a955b4011c6121509b402430c02494f8901562a5179c6904c5161808229e09816e308888357514dc60208c8a4728be8c510069d00b71844441a40514c945c919e7512dc60208c8cea28b0c04114fa4c5161808229e024c468552b6beab14dc60208c8d6605b8c22220d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0xa168306092f8204870101f380c12620407cf030498c1024420a16850409100203e800c26800613410200678084bec00018a0000c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x101c4804590fc228af6248871102c148386d804412e02058450f04e7838490c385ce41a84160c43d903848fc28f5381665a50a3d4984a2884228e340e1242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x171e038b1f1d054deec2a6f7e1422ca09e0f5425143a248987)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xe17430c982cc64be78301338)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x6e1eb0370f571b87b38d02df46816f8340a83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x7091b83848bc1c246c0e123d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x158c04ca0cd823b2efa31af5a8f194f0705d5c2e3c08093cf48f194c478ca745c83ae30962017979a8b9075a5b87122b16988f16a88765dfa58438c24b1cc135726c9a7a345640662a158493ce534a6ad205066d52793cd134b89070582a4b2e252597120f194cc78ca3c4960761e329e8e0babc8c30d4284595093cf0849e7b878ca644444c22226890f194ec82e3624333c520b91c105e5747c68183e449d1e2d3e8f16a8c765e00382c2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5410c7aa086346e16ea2e3c09538b6c160fd7824f3aa3c6518521133a882e941c36b8a001e5309620a782a20bcbf4a9c0fd34bb4f9184fb84c274365e3f8e4bb4e125da678c296f05e1b474d8b7f0386d6c22c0329912094bb4ee84500c12a61508857b9498bc49f92be52202268f069832033019019911a17708b0bcc318dad158b4d0c6746e4d4a4f442bdd9f8f6e8fcba7c3260b23c97ce2215ef10c970c841b592b25e620817b0a835d46828054094a39d8bb74d050763265923f174b0458ba8d487c24175f130a5bb1786b681c36ba7d0616309f6f978e844da57147b838d3c979510d119ce67f0a6406653b176e1a0a160e8cbb0662d8d21a6829ccbe1c86a7e86d3a3b36966c851ea50e05f586e5434368daf8386d7c25141a6a32fd341481198b640c80cd0640669),
      (12, 0x590f352106d61622db8841b5a578bbf1592f34ac80d25066a65619aeaac4a70c6bfb6633fd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5411bba54c2a5ee679cf583ae78b8d8b3df1d12e938ce283d54ba4e63c9eb1d8a64f2ec65d66041473c5c6b19ef96cc0828d653bac3020a7ddef9b8cf7cd260414f329e720c27dc09749bd62a1991852dddcce3041665790b32c3a5d25ed484794a423c65211e3a908f215045e2ec5a49752ea4b6565f064ce883267436a17d4384aa59c250e0ec594f753258b6565f5a6be24d171bc67be6aba2313d94e524614b757338b385995e02ccb0cda59da72421d365660d9ef9c0e283d36a1fe7384a1bdb4b25cdc5f116cacc3b7ca419b4b260dc65846cacc436967716cf512d959846bb8ffb5dc5f5a8975ad3658568b8deb3df3599b1642ca71bd372a19b21f3582ccb0ac62525628a8030deb1d86f57ac082b25f2ea52f992c97910e0bb83fe5caf6e2d9ea656cf514b58a0d),
      (14, 0x14847f2a423f55211fb2908fdd50464cc624e163126f31893898c49bec624e05212272909129484896a4244c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 2, 3, 3, 1, 1, 0] 8 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1f214dcf90a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 3, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 2, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 2, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xfa08f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 2, 3, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 2, 3, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x800d8ac006dda06371d1912fb898dacc386b762802cf090bcb8b8020c50059a2636b51016dc870d75430383a181ca90b1a658485e64242f360e160b051340818dc5c006c51ff2254fd0bc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x49057024645c32322e2908aa6c785546381dbf1b00f3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0244
