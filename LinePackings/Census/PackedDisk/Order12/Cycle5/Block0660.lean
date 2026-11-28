module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0660

private def images : List Nat := [
  0x119650910ac9e73008c122135d6efb28806523279c6920048332d47c66b4080433ad56cd71200ce12a934c6ed51002652ef3c5331008a33ad06d66911006532934c5f79d523badcd818041180483ab34adb75008c11a134d6ef30804822577b5751100642a578bdb53080472216ab57311006532379a5f511804732778a5753100262a977c533008cc222135d6ef30804722176d5730008a119d14cead1100642a177d5b33100254af56bd31100cc22a514bef530804442b77b57311804652377a5731100654af14bdb50598474d3138d753100264af0abd2b130c075a748a4ab130c0b52327a4ab3308075a748a46b13080552369a4ef11006532d54ce2f02046552ed2be3311006552f34c5ed1180485ab34adaf3100283ab69a56d6095601a512bea93100275a748a56dbb563abe51418047100285ab33a56d00912232ce5d6271180444af55b5f17008c81a48a5d633080484af47b56901804122555b5f103563abe51418040094c01a512bea901002752713a56da2880b49f069c6902880a49f069c691100642a969c5ed0204622a976be331100644af48bdab1100653276aa62f11006552369a5ed62880b523279c69008ce61152bd22930804742b2bb569028806523279c6900804342b27b5691180483ab69a56d1180475a748a56d6008e50912bd22770804322548ddab3284044af48bcad138c085ab34acad3204084af47b4ab31002652f27c52bb008c50910ac9e760804342d27d56913080552f34c4ef1100642a548dded0308a11a134d6ef11804522556ddf101848232d55ce2f100d042a8c9dde5008ce22a926de2901154119d14ceed92040852ef3b4ab3100283ad34d56d0288c122513bef530804742d26d5693004883acc9d5650100612a934c5ed11804442d35d5af0008c50910ac9e701804122135d5af0080433a906cd690008e509126d2270284044ab13bcad000d012a8c4cde50204084aaf3b4ab0100264aaf3c52b32040742b2bb4ab0204622a556ddf111006442d27d5ab1288044af48bced01002332927c52b1100672212bd5ab100ce8224aa5da53080463ad0acd693100273292bc52b138c0442b69acad1180443ad48cd6d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (17, 0x2933e1440d8263650402de8708ae0e15ac1c2b0c206f303124d0d01b202173c2831a040de90624a20a49440c6f4808634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (48, 0x4a5ad68f29814ed432864ec4ed236949db110cc4a769154926969a9e79353d0a6a79d4a41b09281f91e536a14b1344332e849ead093f7a127ed409292264c2cb13d49f9dad3dd22e744d609d03f1c598f372dc4646be8d4c15991af927929863a550b8eb61616f1081bc856f008a01b8138da225074e460d8c800680f84521c09383410186009d8b8131)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x8c95e51ef532313d4b0b1f6616260c2c919859293c30ec61655ac2cb0d8592645a7ec613b34a7b33d84eb744f209613b3ec27695e0eb542e403613b60c276f584ed1b09dbb86e70cc276721748bb09dad6aa252d26bdcadea61f9d9c83e70c745b10e906c1c5990372dc703be94d4c163f1afa7db32af5b33cb8eb73c3d3e081bd056f068941d61d0e1c25074cee1011601968f8451750aa234101dc823738849a617a546e5b85bcc163796f66f3056c2f4fdbcb792d833b5b067cb60cd9b408db6811c6a998cd2b5ada47abb309125c4e0c7e71f1858f31d14583a4122c27665934aa309d6c64a7c2c2767984ed22e1687628be4c276bd84ede2f8de45c77d24a0ea4e86f2ad82cf5b05c2b008d55c6a8aa8ac5),
      (2, 0x1eb668c85adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x4a35ee8f29894ed412864f14ec80a9465c510cc7a764024931c29b2ba136575a6cae74793cd3b27b9113d5a516c44a26b0284c2d1e53081c6b850c9de0717d85091ca2198d038beb3647fe6454bcc8aac99151f2e186a5c30da3ca6e95c7d688666d1e4f74ae904444fdf251aba4a35ea21999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x29c913cb8619a40c3344489e84319cf0633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x128c892514581424132e17d70a554e12706ba520cc2beb3057d6dfa7f4ba34017b3a4d84e44b09cab6139437ac79984e3e57861aba782356023eac03d5c0782af0beb6c4956d22f5b09c85613951662c3ec4a43252091af0c375849a2ac0485405a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (20, 0xcd24ef9118074e4e4e8c5e3c424eb9efa61bcbc4379789c424cade5e91bcbd2b797a36f2ee6de5dcb34a4e651202c88c018e6438c8c8ae21256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x1a8b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0660
