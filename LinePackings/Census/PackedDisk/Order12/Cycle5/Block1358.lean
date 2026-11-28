module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1358

private def images : List Nat := [
  0xacc229c79a6b001286121cd92e16acc17819aa121e558e15b49a0321e564c4401af4441cb012c2550d17b5120126685c4dabd0aa454c202c8119d36584401ab2441cb01282548cfbb51065a602384bac0c820275726f138d6d65844019d444a0b9a5cc202d03095401286121d69360b0120234955bb50f121460125663a1564d4e202a811a17bca0bab86023127b454c20268119d5010ca122968364f75660230d1b28480104e342b2436eb48dd7ac160349a51224034157ab88c20276645433be88011461220f6d257202ac74d433c6c8b4d0c509d43009064dca202d030914b3044019d444a0b0122cb4cc35d5c801aaeb4c834c58abc58a2028e309129c555b30e02392300ae68548b4cdccb458a2028e309126112e9d40bbc0c2a2a2023053b38c8010ca1218f952d1a590c509d230090858c4009d442993341c201256629143490012a17a308e758c400a92429910188812a5165a8fa5a4a409903008eb3a60230d1a28480105671a6d442ab3024a121858d2ce0089033a4965aab1290401997941d5121460125563a1720190754c35de48659ca20290309122018eb4cc35d608a5d8a2024e3091062a6023855b40c80384c22a7445a271501642a2e232670122a6504fbc906531c024055b48c823a6a65811a20462322ab500f9204601a024488fbd14c101d2341056de8a01282548cdbc10e2312e9d40bbc0c200a4a450878d98e0298023853a40c810208349457de8cb524a409903008eb510c509d230090b31ca202903091200190238c35d648031ca20290309121224401955839968b26a202ce3091463a6a202d030914b322a2028e309121a677ab960341a5551e895c456c0c001190758cbac902b392c2029030952429f2a5c456c0c001a4a12091a598e01182550cfbc91053228a5c457c8c001a4e85c834d58a6d1f240ae401a0b22a2ca58099b8c2a35f240ae401a0ba2a2c202c8119d30326233895b410a62a6e202c811a159aa2c202c8119d554ae023051a38c8a215095c456b8c092150b54456b8c033aa20121662912a2a4023051b38c862a8023853b40c80120c509d232296bc1c8950c56a8405326e202c811a15742a0230d3b284812a8401992441d61224601214531d65522c202c8119d35090c202d2819d5a009240aec71a0ba090a202d0719939009040aca619d59090a2029071996a809040aca619d3451b0958455b8c0619c400a968215255a2023053ab8c85326023855bc0c8551e8958456c0c071a040099692154819c81025661154455b0958455b8c08090e302d25119444db0b50455b8c09008811a0cb39758008811acaa31d39008811a0ab31d5,
  0x10ca122cd93e91302d2a2e0568d2e85cc4009d44299358e17ac9a0321e5659c02404bac8c801146122517b697a341640a2e22a677260c202d23095420275625d138d77bc553a30e02392348dd5bb26022a2764d4e202c811a155518023853b40c81224034155b388c855c0230d3b2848102d453d07895b2102d44364779570011461220fa3657302f2a2e0568d2e012861220f6ae56b4c14509f0321a520233626af38d7701246121d56ae165522023053b38c834240121d7a288c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 6, 3, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 0, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x7ad140c1a710c1a720b93020ad0a509dfcd0864c00864c107ad1306276f05195504a21b04a21c0318d5029eb40185f3008665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 7, 5, 2, 0, 1] 9 383 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x120fd7120fd1118fd8120fc7118fd4120fd2118fd31009e4100aa81009e5100aa90f89ad0f89ae0f89af0e07700e07940d876c0d876d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 5, 2, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 7, 5, 2, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 7, 5, 2, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x1663eb134a6e1569041349ee1fc6bd1fc6ae1e2a131e2a151e2a141d26c11d26c01d26c21c17101c199c1bc6421ad43f1ad43619e0f218e8b11759a216646e134a6f1568da1349ef1553c51349d2134a1114ca02134a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2f4e2b2ce7582e50532e505d2e50812dd3d72ce7592b371f259ad62add12286fad295360228b0e285f9d285f9a275b5c202e4a26ab33202e4923218b2021db24b021259ad524b01f24b020232189228b0d21421b2142102021d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x30aa4a31c3cb30aa4832b8c030aa4430aa472b371c259ad431c3cc31c3e930aa80228b0c31c3ca31c3bd30aa45)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 5 27 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x334e33334e34334e36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (86, 0x553d3d5ac85649b0e949bd385ac8574796e859c6b159c6ad46d4e446d4e146d4df51449b46e9e946e9e846e9e658ef3549b12949bd6b4bda5957738949b1f349bdbc56f2394796b2553d3c54f35f49b0e849bd3753e4a94796e65063b35063b21671fb1671fa525a5e51447e5068cd4f62f64ef3854ef3b04dbc4a4daae84c6cd04c6f424aeddb4aeddd49b12849bd6a4bda5a4af0fe49b1f149bdba48e2fa4796af46d27f44414945e08a44414a4364ab36bd6242f35f36bd63415d123843cc404e0f36bde73fc6ec36be233eb71f3eb71c39efad3843e93d45e036bdc03ccf4936bd343bbd373bbd363a83e934833739df9d3843ca37737436bde935853c348339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x68415568414f6637636637626841a068419a675d7262c14d66518862c164656d0562c18d6460a262c19863749b6374a262c1733ccf445e9d566173995e9d7560c5b65e9d55404e1e5b9db35f47325e9d575d61225b9e5f5d61215b9e555c3e9f5b9db2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x90f05f83e31c83e2b667574667573f5d62855d627a5d62865d627b8f61158f61118b56278b56258cd2638cd25f8ef7388d59c28cd23a8cd22c8b56818b567e8a71a66e5b698971636e58428840a58840a9876aa36e5b758678136e5b6e80bd8481c6d384f13081c6a180bd8a6a63e36a63e66a690285421984f13181c69f6a63e883e31880bd875d62725d627382212380bd8381c6d27d52b381c6a080bd887d52c77d52ea7fb5347e21d57d52c84048414048427c718372e3e47b696772e3df7a713172e3e35d613d5d61385d62875d627c40484540484679e74a78495577689a6c4b3e7663016c4b3c75e73474ee6a74ed9973739b72e5f36fd69f7123c570ea4e6df09e6feac56e5d1f6e5d5e6df09d6c4d7b6a69716be3036a696e6948d1),
      (33, 0x6a690198ee586a68fe6e5b954bdc4097784391ec536e5ba496f2566c4b824157674157668cd2648cd2609571aa9571a88cd23b8cd22d6757b76757b38a71a791f1a18a71a98a71a294f34491f1a09373e991f1a492787d91f1a78cd2398cd22b90f128)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1358
