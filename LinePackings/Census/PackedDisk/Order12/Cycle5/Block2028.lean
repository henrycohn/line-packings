module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2028

private def images : List Nat := [
  0x1155920578b0ceac980246e2429e7b8913818157a88c100d2ba0948bd4d04980246a2429e79d180246e2429e7100d2ba0947c14d7518024ee242a27051c234ee453229121f5b10135c0cc12217990155b8cc12216990155b8cc12215b10135b8cc01152a20578b0ce12216a10135b8cc408045424cb51e701194988d14add601154888cf4cd9601152a98577b51001196988d14add501156888cf4cd9512216918157a88cbd14403e4c3091082040256c662a4f33a37a804b2b51212216980cd2add48204025aac929e701152b88cf4c59412215918177a88c33a35b804b2b51212215980cd2add692880156c67220d01154b88cf4c593b4102056466114f0564a23ee2332293490205e8e61151159860468e411528808ab08cf4cd95b808a918547c10da8910918177a88c04102356c463a6b05184546e2449e7a99d6888134b08a038c244ec4542ad659440468e30912b8910918157a88c05144646e233a69]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (9, 0x79ee21a4c8441f09165a3441f440c4c2029d3a067b7001aff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (8, 0x67b6098661305a20b158a2c4a8ca861126198c81ef2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (76, 0x7a3815c1f897618e5b8e0a707e61a863f6e383d29ea06a1989e8e04707e2dd86386e3825c1f9a6a18f9b8e0e4a7a85a86606e3821c1f976a18f5b8e0d667a7599e7b6a197df166c7a380dc1f8a7618ddb8e07707e65a863c6e383129e9f6a1979b8e06707e59a863b6e382d99e9c6679e9a865d62548199e9b6679e5895985c47c9712255435f969f394e18b5385a45435fd69f3a3a16c150d7d504649386313a176900d84467d85385a340361919f633a16bd00d834a7a78e85d840361519f623a16b900d823e47a0f91f03a175cd1216)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 0, 4, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (33, 0x240735861d4a18722861a6640736861d4618721861a6230730861c9a1869b901cd218750861c82186978c1cbe18725861a6a306b1861d12206c5881cf620718861d3e1871f881a3e20719861d3a1871e881a420070e861c920067f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 0, 4, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 0, 4, 4, 1] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x250bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (35, 0x240738b61bf2e866bb61c2ec9e66a62b369875fa62ae678c1ea62b3298acaa62b2e98ac9a62b229875ea61d729875da61d6e78c1f9e307698aaea62ab698ac7a62b1ab066da61d6a98759aa016698ab8a62ada98ab7a62ad68058c9e30e2685ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2028
