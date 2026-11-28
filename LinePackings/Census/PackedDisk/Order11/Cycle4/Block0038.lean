module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0038

private def images : List Nat := [
  0x1e245144019938c848a28803322f9a04c3008aa3e356c04893cea20004040c2429ed9890e990066468a1221451006649f27a46c8d14401a0f48d94928803494403e14624678008a408cc951c7abdaa8c9020128674c80121b05020a23eb369c69030c28ca8e59523a3d30930c0228748a5f26180453ccca90024424a300487308a8ceaa12204019d3a31402310233a7584048710065ce8c30048ab08a7c674332640090e82980229c6122159b0cea90024424a8008a408cca4dca12204019d59b20243880332925554403e12624679a8807d60c48ce243aa6011509300a201f0931233ba291b292510067a8808ca8c48ce2442a60114f9320a201f2a31233ae291ba926100603d2364a0a200c793daa8d102012a244144019927820a23e5569c699bd236468a200ce8a46c9d14401a8f48d92828803414403eb2624679008c820465d5f17a46ca494401aaf48d9282880301e91b232510061ba29951860114d8bceaa4d240097148dd59b0803198e98804546885c52374e8c200ca1224c200cea45e244944019948bc0454902342ada808a7a04684daa61011951c919e40229e811a156a8489308033ab19008a82046755aa01192408d0abea022a08119d36c848828803328f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1520 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 4, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1521 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1522 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (84, 0x1214931f0c291438c70b1320141a100009f500099e000a031d54ec1438c40b13390b131e141a0a0009db1443be07112e141d520010bf000ef80011eb1436ec14190b1213d212146e1214911637f2141a060009f3000a0c1a37f91637de1637ec141a02182df21637ef141cf10010bd00120f1114c90b134307126f1114620b13290711d21114e60712a81215661115d012151711165e0838d50b13440b132a081a230f12fe0009f400099d0009bd000a0d000a04000a020c5cee0858620838cc0838d20b13420b133a0b131f081a160b1328081a1e0009dc0009da0543c90712700711d3051d64030fa30010be000ef7000f900012100011ec0011ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1523 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0x2e092e2408de280ca61418cf1213562409122409112a08d21619ab280ca824091024090d24090e24090f2208d11a19b3280ca91619a22000132c0c342409012409002a08c61619a7280ca52718241619ed000dc22408f42208bb20000b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1524 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1525 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 2, 0, 1, 0, 0, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (16, 0xa053209a23422860b13320b1313081a150b13020009dd32097a0011ed310a270b132f0b132e0712050f12f3030f53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1526 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 6, 4, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1527 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 4, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1528 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 4, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1529 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (94, 0x400c07400c0624092024092124091f240923240925240924400c1e2408e22408e52408e1480c7a460c77280cce1619ae3a0cb33a0cd93819893a0c953a0cd83819823a0cb238198c3a0c9838198a3a0c97381983400c292409372409342409362409352a08e82409412408f224094024093b24093c4508d23600092409182409152409172409162a08d43d090c161995280c85280cc3280cd01619ad1619963a0cb73a0c9a3819883a0c99381981360002240914280c87161990280c86280cc41619a31619913a0c9b360005420059400bff400bfe400c143e12b72409082409052409072409062a08ca3d0aa2161992280c83280cc1280ccd1619aa1619933a0cae3a0c923a0ccc3a0cd73819853a0c913a0ccb381980360000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1530 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (62, 0x4a0aaa6508e8611f586309a258169c522a2e5123a05816ab522a2c551f51522bb55139244a0aa552299851270a3837d55b1a664a0aa9512004512197611f575123875b1a3d58169b5f337b522a201637e25121b35123a15b1a47572b96522a1e1637df512011182de1522b651637e151273c3837d45c1a854f0af8522a255121b251239f4f0a425b1a4c5816aa5816a9572f3d522a2f522a210c5ce9512010551f50551f4f522b7f51273b5139234f0afc4c1a974a0aa44a0aa3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1531 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1532 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1533 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0x551f4d690a1d5816ac6f0a1c6c2276551f4e6b1ff84a0aa6690a1a660ab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1534 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1535 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1536 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0x2208e72208f02208ef2809512208d82208da2208db780a8d280c73280c712208c22208d3280c74280c7928094d2208bd2208c9780ab37208ee7408fa7208c37208c47208d67409197208d57609567408f77208c07208c17208d0700c76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1537 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 1, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1538 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1539 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1540 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1541 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1542 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1543 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1544 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1545 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1546 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1547 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1548 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1549 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1550 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1551 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1552 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1553 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1554 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1555 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x82134c800cef7f0cef7d1fb27a00d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1556 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1557 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1558 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1559 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0038
