module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0790

private def images : List Nat := [
  0x7c8808d142331309100fa284662400848c2429ed28812a208a645e7040807c94233120780924094c34004abc48944ed581c4540c26511200271119cc4acb51c1699b8ad3001122986152487500f91151434e304c8a7184ca220003e445450d38dc68548014d6868812438d0551a5540807d6423312c352220126953e4a409f4800cd2aa0403e5411989929027d600334a02328811a5172c4874c803556c8d60403e4a1198954404a204c71a42542440190d755511218405246751e024902530d048e0b9d5c56980e33262012ab4c692011e81298683aa40266c30951954047a04a61a00240d56384892dd4201336184a88810938c8551a5102b0619c892cae33262012a954692012081298674aa024102530ce12152300957b22292a860120f6244874080355ab98810351126396533a15200535a1a6a3a6400a2b4345075480349ab4818e32e700090535191100934a9ec740cbac80241448740803556c9b99032eb200905141127181451193638cbac00241586a384024d2a8d18e32e70009050198e100934aa240560c74ccb48c80ab94c99a0918a15580ce695331566b019cd2a626951a0121657c62a01288131c6955c40266c309518a84861014919cfa00924094c34048a3c04534f1989147808c51e33012543090a7c1a6831c201269550ce6444024d2aa0094888ce6266b33993100954aa34500924098e3426e012b0331424514243080940ceac8048204a619c243aa401a0b64c4a44080349aeaca8024102530ce61a931008e4aa2e980958198a121c6654402412a981c23308a84914550049204c71a00900904094c3392374d7581d8401a0c70804aad33201d0532a69246673262012ab4c40a950c24322f289488100693db5950047a04a61a0e0560464ccb48e809b88c8996918284530c29410e12154300927b22272206012ad54a636453571d44030d3a880472d3171995100905a66663aa400a6b4404874080349aba99c881002ab552121d5200d06ae6403a14530d248c8063a8a99a0919013651513392334112200556a9e01524c2291079d541218404a06751d34808c58cf1010d0aa84e921a242a8f3024c2400c229c61524883a04026ac3095381a552004e5a1ac710099d0c25440e201336184a88086155d05224d530487101491a0e0560a230d248d5401228131c69014243080940ce048047a04a61a121180d441447540eacc468312b2824fa9151434e3,
  0x10100d2411cc552a201a082398a93ea8136710196588d944cdc75101533d8b9c40448e808cc8c799691d4119918f32d23802ae22a42434e67080bac184449c6ab172800891901254594121e730184ac1c254d3034d8b7540448c54438c024daa8400a23eb3121a740a8a7c240230ea9090c202b0338068b16e980891b8d162eb30112370a086d640228f20288fac04869d80512349090f3d0d162dd30112371a6c5c2a02246a1410fa4806695ea0124815186801d3a919132d2334914200506a9f25008f40a8c3424a01208151867554024102930ce012b3119d14adb47890c2025032eaf012481298680095988d07256d202af122513b56243a6401aad5c4023414464aae480489308a855e7029027ca00334b251011a3046724066444024d2a78090a984893dab00a145110e9b4e013a6401a0d5a404854c2449ae5b815988d062565]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 3, 2, 0, 0, 3, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 2, 0, 0, 3, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 2, 0, 0, 3, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 0, 3, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 3, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x152dac065c4c012df7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (86, 0x7e33d4525429282aa0931529c9ca8482238aa111c5d0fce1ac8e5cfc472e8e262b399292b244471683521dd0cb43e8b85c7c90d14622584f112c19088e27c447148472e74220deb9106f608430b8400a3b112c298e87bf87eb02c3d09b4111c570e87bfc70aa4236575f1b2bb005586ec341d1819687e0cb43e065e1946cac480e6fa30737ce839be5c169d060b4e7205a73d01c0be86a40a43520501913438c605845c4c3c2c532e152616089615844b0a82a419c14163f888e2d84f0346255aaf111c5888218502ac5481968980fb966075eaac341d2415629e0d0744065a25c189c921978b30b908f8558a9c260c901077cb0737d00314d641cdf2a0b4e8206272382d39e41007420702f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (89, 0x7d33ae3e9a2ea306f64e46934834fc6450ed29f4c94cfc8de67d33a83e9a2e22857dd10393c881c91440e4ea1869390a9a18816379111b3820d4031069f8e7d32563e992a9f91bd0fa67568163783f23721f4ceb4f627747b13863c8bc01e49ba0ec3642742daf3a16d81c89d44e44ea6743bf43a1dfa9c8e4d0c257c27127ae3724f71b94a200694e06a5bf0371e1e80d29bcda9b38612d623096b19a96fc4d07f62672b261a93f897171fcc820686259191130058897c08447faa2240083095cd110ec5088762a42359c20056d08980687492103f5afa1e879608900cc447ed05e2dd92f16ec1693764b49bb41561680d088897171f8b8b90019784c2d22cf839df60b2ef760e77612ba6e395d3564ae9afe5502d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3f234e2207255103928861a504f1a4aa715b50446cde834ff541a7df1f91a7938ada67e468f4c2a9b25151fd28a900af384e111c5cabce0707a12784c5579569be3088e2cc6a43bcaa171a482a3ba6154d520a8ec2238b74c2a9a10028f128a8f03d09b5482a3a24151d4341d2008039f1a90298d481506a3f18aa2619482a3e24151f9544b18985537482a3da4151f55266fc1a1a50539061a947e0938adc4a2264e4e2b71a715b84447160905479482a3d0683a3d400a3008039e3d8a6d1ec50d0e85b627227523913aa1c8e4d8e877ec7239351e85b91b8f1013c7260034a6c4e2b5b9b8f0f80694da6d4d934e2b5c1a0fd406a4fe43527f34d05d226840a920a8c4985528482a3088903d930aa4e971b0c200576a51519c7a1e5a922dac482a30068449d1c05d28e03e1),
      (3, 0x1f91a74e46936834fbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x2d0e9cd30abaccf4fa74c2aebb291acd30aba8ca46cc3a16da31cee9188aaf09855e005a73a26157844471469855de111c56b8c830930abc89855e34c2af1381144d68787e9855c22ba6b7261570c44800e9855b411201936cdefdae6f4cd737a73913ad3789d95b66f7ad8277b6d9bdf36cdef06a43bed737a46b9bd1b5cde95bc4ecede27666d9bd93609df1b66f66db37b16e13a53709d25b66f74d827786d9bddb6cdee5b04eeed7379f6b9bcf35cde81a41a12d50e1d690758b409e199268887926a4341b3733d3f699264a8cc614565237cb24cea5926754c71c08622b393058f68d071640b4e7f61974ab058f6444713cbf2e5c5e3943aed8a4d76c524b858b3341c5782d39f96c210cb449ed2e2e40ad0f0f0ae9b60b32d612e2e41088ff51625648b12b25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x881ca18625764312badae6f9ad737998625688d481546a3f1b14254a6b9be6448c48d4e41890c4ace88a10d43c0e10f62c927227556b9bca9b8f1040694dd0c4ade86256e8d49fd1a4156c1a1b0a850139a207289f84f86fc27c2840650bf09f220e1a930402463d8ae3c082bf5f84f8cfc27c57e13e3bf09f1130abaa9855df809e990683774341d0c1a10fd60b1bb33d40b202b9460b4e70809e9a404f4cdfc5c3cd027896813c43f09f31ec04fefa027d790a9ebe03b1dec05007d34453e9a21bc05399ea064af214e8780b2f3bc0a09da7684ed3b411e8791b24ceb1d25c1cea0bb67497143a4b89dcc2550e502f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x8f892f4709a91a04f5d1615828c899fc6cc9ca325d1d1614fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1252e7c96ac00494b9ea4a5d11232bb795990ac94ba46465a1c012dfe9297494a061c64f03a1252e7b929748494ba26465a1f212a95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x26246773123a39891874bc94da5e4a7d2f252f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (86, 0x256624d2b31bf95995ac94b9c24a5d07252e5613c0d14f1608e4a5cdd252e813716f7c8cadde465999232aae959903c94ba2e4659e72b326c9196c7004b808025c45252e71929746494ba124a5caf281870a3b317c94b9be4a5d15252e829195bc48cb3d246599b232aaf909535ce487468a453d45229d440e474d4285e56622d330e1a9598f34acc6c656654d2b32cf9c90de4e486ea72437b3921bb9b0b4e4d85a6e8611df252e6399870c8d4814672436f3921b59c90dc4e486da72437336169da0850b4f9a372661c273c5824998710c94b98a5e45072f22840d07424ec076a7243113921869c90c4ce4861e6c2d2f3616969a850c9b8b7c2661c45232b3599870c48cb24a465965232a8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x12f24059792034bc901e72467939233d9c919f4e48cfe72474d3923a7a60db5d2c93a25e49112f24899792454e48e9272474b2f23e69791f3cbc8fa27246433923229c9191ce48c927246e9392375a592934bc94665e4a35491a48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 2, 0, 0, 3, 5, 2, 1] 8 38 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0xab0f7c5587be6aa426d552135a90b5c53c7ceaa02d734f1f3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 3, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 0, 0, 3, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 3, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2b211755908b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 4, 4, 2, 0, 0, 3, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 2, 0, 0, 3, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 0, 0, 3, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 3, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 3, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 4, 2, 0, 0, 3, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5702f7ab817cf5a0b69)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0790
