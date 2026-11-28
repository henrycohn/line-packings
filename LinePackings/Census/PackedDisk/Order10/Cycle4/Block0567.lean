module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0567

private def images : List Nat := [
  0x1c8118049c14c7890a20270330801464c53ce9129b030269238025498479d317204d9c00451e514808c1adc6610098ccce58ccd9a0408b88a64e22011e7520024498479d5112a4e30229230ce9a0408b08a1220e3024a2314403e50121a710091721476ce137890a3b0800118811a6b740ce990026c10a1220401973732517808a3b50264e20228ef40804720469adb0121c401a71628ce890029b50a1220401a6b7310203651228ef34264009af428801464a434ef200536290f3c48014a0a434ef4081383c8a3b404538c2935100114811a3363804620468cd6e0118811a515b804530c29410e0114811a516394403e32121a70119040a6b338487a8809c0cc1220a2026e3300454102930ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 3, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 3, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (86, 0x205e0102df0e3e9070ea038f9c1c3a30816d040b9c205d21c7cd0e1d1040b50205c2040410202201010c0806a040380201b840c00205f40405c0202d8101380809a081e4040e807209c387b81c8240e1ec820724103ba081de12320070f601037c081d2020c581063c0831c0415f020b181058810450082180210e01086c083fc081fb08176840b7038fa61c3a90e3e8070e94205b0102e508174071f3c38748102d30817001011c08092040480201d8100f408078040640202b040bd4205fc102f90202f810178080a204050020cc01066c0833404234041038208b40847204238)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (56, 0x6257a1f2dad98a6250ea53e7e5b621e0a13c2d5348284f11f5140a1d4ccc54b4c069a60314a13c6949664a74f22140d894be7cb4a5c27b941d28f9f88b09b5283742a5288a0dd27d449283a5a917a1300fe506ea4a4a5941d31109dc8079a3e7e19d2260da62c748993698b9b4c54c90ec588df2c470141978a0cbe506601606493036058126443ca1e1da8c180460c042c0d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (96, 0x287553315293017e509e84a4b1253a6d10a02c4a613e5a72e13d8a0e9c7cfc89ab9c141bb27add2506ee3ea26941d4148bce9807e28377a52528a0ea2884ed3e5a69f3f1e4b4253d6e7a34ac4f5b90fa899088a99eb71a52524a0cc4506642833293035c58122443c91e1da0c181060c0ac4a533e5a42e13d5d8e767cfc19ab99141b45fad4a506d38894ebb1cf948bca9807d12366391b0a50d04884ec3e5a39f3f024b494fd6a08cd0fbf5a6622539088aa124d6252500a0c985064e28327910f1478764305fe182ffb12a30f96c2cc53376740bc38d2091d8509fb7ebc89427f5e1c32ece88662a6a6030048c82e46367230fa21400981b42c09b),
      (10, 0x18960c7cb6e66298143aa0f9fa9048dd284f2cf62d0a13ce7d45e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 3, 0, 0, 5, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 3, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 3, 0, 0, 5, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 5, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 1, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 5, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 1, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 1, 0, 5, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (2, 0x2a861d4830e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 0, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 1, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0567
