module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0217

private def images : List Nat := [
  0x7c8808d146624709100fa28cc48c00848c243da558812a208a8bced040807c94662460780924098682c04abc4891dab801c4540c2a224d00271119c9595b51c1699b9a601011229861490ead00f9115169c6904c8a71854441a003e44545a71a5c68548012d0d90812438d0a34ab540807d6466246c352220112a7ca6b48dd589d8402a0403e54331239ad2375227610002328811a2e5cc4874c8032d91a560403e4a3312354404a204e349a254244019aeaa55112184048cead1e02490261a0b48e0b9d5cd3008e33262011698d292011e8130d05baa40266c12a27954047a04c34160240d56391258dd4201336095138810938c8a34ab102b0619d25952e332620112a8d29201208130ce5caa024102619cb121523008f6468292a86011ec4c4487408033573a08103511272cad33a152004b43646a3a64009686c0507548033569981af3aa511a480351911008953e4d7c4eaa4c69200487408032d93a3db13aa931a480141127180a232b26bceaa446920186a384022551955af3aa511a4800198e10089546440560c74d6919c80ab94c9c12338a15580ce2a66c1566b019c54c586951a0120af8aa2a01288138d26d5c40266c12a278a8486101233aafa00924098682c48a3c0451e33609147808c3c66b012543090f83566831c20112aa48ce644402255490094888ce4cd6d33993100895469450092409c68366e012b0328486d14243080819d3ac8048204c3396243aa40196c9c44a44080335d59ca8024102619cb61a9310089545ee9809581942435c66544022553881c23308a92291550049204e341a0900904098672d2374d758308031a0c708045a674201d0532b248ce673262011698d00a950c2445e568948810067b6b3950047a04c3416e0560464d6919e809b88c8ad2338284530c2821d3121543008f6466272206011aa952636453572880330d3a88045a62f719951008b4ce2663aa400968848487408033575999c8810026aa54121d5200cd5ce2403a145324919c8063a8a9c123390136515172467341122004d53e801524c22a0f3a55412184040ce9d1d34808c19e2a010d0aa852435e242a8f3018484c0c229c614910aba04026ac12a6781a552004b435ec710099d04a89c0e201336095138086155d0449ab5304871012342ae0560a2324919d5401228138d26814243080819d3048047a04c341721180d4408eaac0eacc46825656824fa915169c69,
  0x10100d24118aa3ea201a08231527ba891b2503a88088d944cdca200d43b9aa940a8102808cc8c7ad233d4119918f5a467802ae22a4869c667080bac088935e7a355389502010125459443ce330184ac1ca9a4713c9aa7d0a810054438c0235509400a23eb3434e348eab746656980a9090c20206750078354f9150203cf06aa922a04078e2965265598120288fac10d38d8051234921e71d4f06a9f22a04079e4d546854080b1c52eaccec201ea01248130d0a81d3a91915a467349142004d53e325008f409868564a01208130cead54024102619d3012b3119c95b6147890c202065ceaf01248130d058095988d04adaf202af122476ae0243a64019ab8d00234144655c9980489308aabcf102d2374e276101251011a30ce48c06644402254f90090a98487b57300a145111369de013a64019ab4c404854c2435cb9b815988d04acad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 2, 0, 2, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x152dac065c4c012df7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (86, 0x7e33d4525429282aa0931529c9ca8482238aa111c5d0fce1ac8e5cfc472e8e262b399292b244471683521dd0cb43e8b85c7c90d14622584f112c19088e27c447148472e74220deb9106f608430b8400a3b112c298e87bf87eb02c3d09b4111c570e87bfc70aa4236575f1b2bb005586ec341d1819687e0cb43e065e1946cac480e6fa30737ce839be5c169d060b4e7205a73d01c0be86a40a43520501913438c605845c4c3c2c532e152616089615844b0a82a419c14163f888e2d84f0346255aaf111c5888218502ac5481968980fb966075eaac341d2415629e0d0744065a25c189c921978b30b908f8558a9c260c901077cb0737d00314d641cdf2a0b4e8206272382d39e41007420702f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (89, 0x7d33ae3e9a2ea306f64e46934834fc6450ed29f4c94cfc8de67d33a83e9a2e22857dd10393c881c91440e4ea1869390a9a18816379111b3820d4031069f8e7d32563e992a9f91bd0fa67568163783f23721f4ceb4f627747b13863c8bc01e49ba0ec3642742daf3a16d81c89d44e44ea6743bf43a1dfa9c8e4d0c257c27127ae3724f71b94a200694e06a5bf0371e1e80d29bcda9b38612d623096b19a96fc4d07f62672b261a93f897171fcc820686259191130058897c08447faa2240083095cd110ec5088762a42359c20056d08980687492103f5afa1e879608900cc447ed05e2dd92f16ec1693764b49bb41561680d088897171f8b8b90019784c2d22cf839df60b2ef760e77612ba6e395d3564ae9afe5502d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3f234e2207255103928861a504f1a4aa755b50446cde834ff541a7df1f91a793aada67e468f4caa9b25551fd2aa900af384e111c5cabce0707a12784c5579569be3088e2cc6a43bcaa171a48aa3ba6554d522a8ec2238b74caa9a10028f12aa8f03d09b548aa3a24551d4341d2008039f1a90298d481506a3f18aa261948aa3e24551f9544b1899553748aa3da4551f55266fc1a1a50539061a947e093aadc4a2264e4eab71a755b8444716091547948aa3d0683a3d420a3008039e3d8a6d1ec50d0e85b627227523913aa1c8e4d8e877ec7239351e85b91b8f1013c7260034a6c4eab5b9b8f0f80694da6d4d934eab5c1a0fd406a4fe43527f34d05d226840a922a8c499552848aa3088903d932aa4e971b0c200576a55519c7a1e5a922dac48aa30068449d1c05d28e03e1),
      (3, 0x1f91a74e46936834fbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x2d0e9cd32abaccf4fa74caaebb291acd32aba8ca46cc3a16da31cee9188aaf09955e005a73a26557844471469955de111c56b8c830932abc89955e34caaf1381144d68787e9955c22ba6b7265570c44800e9955b4112019368defdac6f4cd637a73913ad3789d95b46f7ad8277b6d1bdf368def06a43bed637a46b1bd1b58de95bc4ecede27666d1bd93609df1b46f66da37b16e13a53709d25b46f74d827786d1bddb68dee5b04eeed6379f6b1bcf358de81a41a12d50e1d690758b409e199268887926a4341b3733d3f699264a8cc614565237cb24cea5926754c71c08622b393058f68d071640b4e7f61974ab058f6444713cbf2e5c5e3943aed8a4d76c524b858b3341c5782d39f96c210cb449ed2e2e40ad0f0f0ae9b60b32d612e2e41088ff51625648b12b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x881ca18625764312badac6f9ad637998625688d481546a3f1b14254a6b1be6448c48d4e41890c4ace88a10d4380e10f62c927227556b1bca9b8f1040694dd0c4ade86256e8d49fd1a4156c1a1b0a850139a207289f84f86fc27c2840650bf09f220e1a930402463d8ae3c082bf5f84f8cfc27c57e13e3bf09f1132abaa9955df809e990683774341d0c1a10fd60b1bb33d40b202b9460b4e70809e9a404f4cdfc5c3cd027896813c43f09f31ec04fefa027d790a9ebe03b1dec05007d34453e9a21bc05399ea064af214e8780b2f3bc0a09da7684ed3b411e8791b24ceb1d25c1cea0bb67497143a4b89dcc2550e502f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x8f892f4709a91a04f5d1615828c899fc6cc9ca325d1d1614fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1252e7c962c00494b9ea4a5d11232bb795990ac94ba46465a1c012dfe9297494a061c64f03a1252e7b929748494ba26465a1f212a95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x26046773023a39811874b894da5c4a7d2e252f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (86, 0x256624d2b31bf95995ac94b9c24a5d07252e5613c0d14f1608e4a5cdd252e813716f7c8cadde465999232aae959903c94ba2e4659e72b326c9196c7004b808025c45252e71929746494ba124a5caf281870a3b317c94b9be4a5d15252e829195bc48cb3d246599b232aaf909535ce0874688453d44229d440e474d4285e56622d330e1a9598f34acc6c656654d2b32cf9c10de4e086ea70437b3821bb9b8b4e4dc5a6e8611df252e6399870c8d4814670436f3821b59c10dc4e086da70437337169da0850b4fda372661c273c5824998710c94b98a5c45072e22840d07424e8076a7043113821869c10c4ce0861e6e2d2f3716969a850c9b8b7c2661c45232b3599870c48cb24a465965232a8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x12e24059712034b8901e70467938233d9c119f4e08cfe70474d3823a7a60db5d2893a25c49112e24899712454e08e9270474b2e23e69711f3cb88fa27046433823229c1191ce08c927046e9382375a512934b894665c4a35491a48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 2, 0, 2, 3, 1, 1, 0] 8 38 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0xab0f7c5587be6a8426d542135a90b5c53c7ceaa02d734f1f3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 2, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 2, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2b011755808b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 2, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5702f7ab817cf5a0b69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0217
