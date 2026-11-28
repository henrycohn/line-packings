module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0044

private def images : List Nat := [
  0x9808a71848836f57008a81848936f5b008a71848836b30008a71848836b303af511a0b2b648a020e408d2bacad8a804a204695daf051f722a271a66c052ef1224d2ae06ab8804cd8ab44e3a28049204685daf05a752322919dea01848a308a95df1010cea284895db1121568180474ead0308a8184893ef5740804d58ab4ce312004bca067556d01046a314895df10188c9204aa45f7038804cd8aa44e3010c29b1d0b55691010a81a54bbcad0280492046855af011428d192bbce92004ab38c8855b301048bd18674d71638804cecaa44e301046bc948855af0088ab38cca4533012f511a0b6be48bd4807c94c8a467012d3119d55b608a3c808d94c9a467bbc04920468556d2023762a671a6ae201f7552271a66c95c04820467556db54048204674d6d7dc808d14c9a467ad8807c94c8a467012ef1224d5d60603c808d14c9a467054807c94c8a4677d0049204685d6d202b763a6919e2a202765322919df4012f11228f6ae46adc048204674d6dbc8807d14c8a467048807d14c8a467054048204674d6d000807c94c8a46720048bd18674d7120046bc948855af7a4779c68a200cc7a4758de4a200cc5101684a8f48ced5101484aef48ced6101654a9148cef6101454af148cef5101265a9079c6951012652d079c69bbcf16d64a200480090471994bc66b011428b0ceb56698a4775ce8c200ce122407a88ca5e27510148b2d279c69122407a88cb56271100c92154bc4ef69a407a04ab562505257229e71a62c880829b0ceb5569052cf1224d2ae069804471994bc52b052d32322919dea000828b0cea4d6901a006a04aa4de50004471992ac52b100c49b910b55ab1100aac112bbced3bdb58de481008a30808bc2547b4ab3080a922968bcad600829b8d0bd5693ddf54c64a1008c1cd357c6cc3008a1a5778ceae3008c1180e942d54acad3c5f74ce8a1008c1c5337de8c3008a1cd754c6ce3008c3080874254bb4ab909007a88ca5e273080a82254bbcad800c4409549dded1180e44a16aacad1180e442d49acada9a006a04a95de52cd716d6ce300480205271a17695752080892a16ab4ef01850b31d5595330184ea32d359531300448d192bbd2b1180ebc910aacad300449b994bc52b3080aac112bbcad1180cac1d69a4ab1180e92216aacad1180c9bad48a4ab30808aba12bb4ab3ddb58be481008a1d5778a66e3008c041d511a57595a8b80828b0cea4d693d5b37de081008aa004471992bc52ba00828b0ceb4d69909006c0ceb55651ce375a6ac200ce91a006a04aa5de51100ea29969a4f18004471994bcd2b40044819d4bcd6d1100c92a968a4ef600829b8d0b5569,
  0x2015471848836f374004bc8c2451ab011429b994bc4e9011428b292bbce9a804661148b3e337004661148b4675aad23836f3710061014491914bc5ed0004661148a3e33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x55eaf2c1b350dcbe80dcb312b65172a27b407bbfa0553d90554592962f42962f328895c28895d28895e07bbf823c54623c54727cf5526ce43055e6b2564702486c82486c923c56723c5680557d70027a807bbfb0553d8055458055eb4221b0e02e37f2175e520638507bbf91c534a1f4a8c1ed0ef1dc8781c51ef1b75881498e000198e13640111c9b90027aa07bbfd1a500105545611cfef0f13561a507f19f59311c6dc180c141706f11691ff00198d15c5f51498e100198f136402128a8f11cae70027ab10861b0f13580812490e218b039abd08124a0daa44039abe08124c0553d7039ac008124b0cd0ce039abf0b123b0a1e810992de00199a0027ee08125407bbf2062a100553d404543b03996002e4b101463a00199900199b0027ef),
      (18, 0xe184f0e18520e18540e18510e18530e18500a119d0a119e0a119f2d183f2d18400a119b0a119c0557d22a27b507bbfc0dcbe90dcb32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x14934b00198913691511a79d14a07e0019973927ed0812473612b33861213498dd0b124637935c37935b3612b2351e553498dc0812480b12453313303313313200d03104063081312f05bd2e0ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 9 382 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x47062d4806374806384806394705a34705a43d0db83d0db93d0dba3d0e033d0e043d0e054506364606264505ec440d84430d7e409f8a409f8b409f89429f61419f393e12743e125a409f853f93f03e12753e12653b97a33b97723e12563d0dbb3c1aef3c1aab3a1afa3b982b3a1af9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x4a18df499251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x6190e060140b5f8b72581c6e5e1e515d9c6d5c91345b8cec5a977159940a581c6d57140a560cec5400f85501665400f94c80f9539e515210e04e1771510b725011344f940b4e17704d01264c80f84b000b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 26 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x67c67b6646816518de64cdc263924d629689)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x6da7066dcaa9880b1286d4d1875d6786d4e985c6ab7b9db484dbbd789b24771d6783e239741709826cc1815f9c8084597e0cf47f0b8e7f0b8d7d08d07e0cf67d08d27c007a7b9db37b9db27ad5e679c158789b27789b25771d69771d6876ce1e75be9f74170a74170b64cdb773f5bd64cd8772c72871dfe6700d0864cd786fdd626e999d64cdc46dbbe96c47276b83ca6a4af2694025688336)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0044
