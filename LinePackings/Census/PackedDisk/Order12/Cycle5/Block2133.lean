module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2133

private def images : List Nat := [
  0xab004bce2853ce3a3004bce2853ce303297209077aa50bae740184f611109c6f41180d7208aa2e760184f611108d2f20184d5110e5ceb71180f8208c9aeb60184f611105d6760184f6111002e740184f611109da340184d5110e8d2f31180d7208a9c6f51180d7208a652f20184f5111072eb60185161112656760184f5111082eb71180f9208c64ef40184f5111074eb71180d8208a011961291371a15a2880946e6121af011d61290d81a54849b730809ab88a011941291371a1620048619d1a2ad312216028937199440804b522c54cef2004855a2da3cf32004853234b3cf32004a63a74b44e912291500879d98e93db730809ac08aa4942646c6011c9435f711813a2890836f5308099b88a61006b46687556333ad40205161152009122198fa2ad19b880b26a2341ab7d102546c601193a490253ec6011918a880a3ee61224d8b080b266233aab40804a424c559e740804942ec551e712254038d651191a288093ee61220d009142198f8aa7612254038d151196019d6209498b29282040b566c33965011963090baba1212257500878d18e449b711811a288e1008a44a877d9b040804b51f3544ed40804a5df3544ed009122198fa2a3640804a49f6544ed33ab60205161152009162198f8aa75ac0c0b366a23923ab8c0b4e2a2312374eb7300456c10a009142198fb2a33b38c0a4e2a2312351002a46ee449a782040956ec229e701152130d7821d551002a32d0449e7009142198f8aad301152130d5821d612212038d45119692040a42ec229e7140c0b36aa23a69138c0a4eea2322903d44bc6666552305144bbe2664d2332040a364e22ad1310025329044aef310025468e44aed32040856cc22a4f038c2b2e64442ad130c0a46e822a4f13880b4ea8341ab88914500879d98eac1b7308099b88a33080a4ee8129f1ba1b5118119288e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0xed9851b927e37250058b6d8c1d4b183a9c30752458b6a0b16d81476a02693dc449390712060c1b381617c82376483d0c901a68a08f06c0f42d80d1ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x212452751710c4be338673b6fc158d51719aa2d2b545a26c7838d51715aa2e1941229688b3e4a6fb084917b445ba672c5e5048ccea2d21c9de364a976c4d52189aa2313543212454c09760c4be2b025db604accb91b817cdbdaf9b7a5f36f2aa548d54a912e46f9552b36aa5668a09142e45942537d6b4603160acdab963728245aaa532d54a652a95d8552baeaa5758889099d45a55336f6786ee14494d1d45c64e8dc075189937acfa5c62649a0f68f4e6d11bdb211de1423bc4806de48890e1d45c53f2a46786fa4f0df51092333a8b4c727794de9b79ac5a8358b4e66f0708491417c561312f8e5f1684be2d016929a2a2426544848a890a15121c2a24365048a89d2ff929bed22244c4248b478a640f14c9),
      (19, 0x444848ea2d1299b7a796f6ef8fb8df1f723db54322243675170cfca913cb7b2796f804248d0ea2d19c9de477df64eb4321bf083394525)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x941fc7283f7a507f84a107f9420f528423248597c90b2a921687223b664476bc88ed88e0f571c1e96383e4468a9d8d15311a2a7a507f24a0fdf941fe32842025083dca108d921661242cae485a2488ec2911d81223b06383d64707a68e0f93223ba2383d3c689da8d13ab1a276e344954b0671941fcb283f82507f94a10819420f928423a48598c90b2c92168b283f9a507f0ca0ff39421052841f650847c90b3292165b242d1a44769488ed0911da31c1eb6383d44707ca8d15071a29e2345423f12ed7e2629072501f89783f13178b9286fc4be1f898ec5c9477e25defc4c5a25d8b3f12f77e2638aa5d19f89773f168c87b30b08f82df898ac1c93f7e25e2fc4c60be2b13f12f97e2613027281f898f0f1463),
      (9, 0x4a0fe2941fbb283fbe5083f4a1079942117242cba48594c90b42)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 2, 0, 5, 4, 1] 9 94 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (29, 0x570c09ac1b77503706886f7510e2aa21c575836deac2e5540dc2a21bd740368694711528e1ba51bc74c16a694714d10deca21bdb403786806f8500df2a01bdf4038928070cd00e209e013d3819026c2e5cc864e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 5, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x2cc6a3d98d49b31a91623056c460b588c46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 4, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 2, 0, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 4, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 4, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 4, 2, 0, 5, 4, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 5, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2133
