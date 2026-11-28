module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0161

private def images : List Nat := [
  0x2748914f19da804dd511a055b51484dc34b00451c00209ea4424d380462458a951e91224f5101033280229f2409868540454a08130cead448710068b24a130c0752714956261813a45e92add49b44881d4401802439848aa741d22f4cd8032cac51013a45e71a44401a08555ed988c0251cc8a573122150114f930d351011a3da71a4cc75440245524008a818489ba8c341d50090d9288675260121b05104e854066266a230ce990028228aa28808c9ed38d20121c401a2c92a147344891d4400806641047aa548cd23651cb3009251011abda71a44884cc023d546020e689123a88000910200cb7498640810951ed2ae00229023519372848810069ba8c8090e200d36514c0114e30a488504401a8a6262f93a15689123a880819d54080c22a52122040196ea31402310234dd584804520468b2ae100cc720925428ea4d6664469200002290234593708803390aac1b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (27, 0x70dc38d8570181a812c15e06c29a4b05cf942af23074086c2e00d856f981a7c2c16aa449614a1578921b8e224bf838e728485dd8c1afd1636a6107f9420ff1090bba0c14c0107e9c18023000a77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (38, 0x1896c0183a277e1f02c4b5e9e9626183a314e4674e029a960022ba2ba74e68fa9cd1f9896b9b80a63461590dcbce5a94023528056417c49cd20139a40b211a25e5292c4b5a9794a427347f580076ac9ab959357ab26ad501dd69cd22139a45252942461da684098d0812d9e0159)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (72, 0x28732c6c2b3458d40160aec3614b050a4b0a1cc99b0acc3034f6582d34892c994292b224c4050e649896bd9439901634f4582bae496db1429254e69eec4b5ad39a7b0b1a87964a9a449654892cb492db72852489cd3fc893142735004e69fc50a471894f614398b8a62a86c2b40c0d3ac609de3034c6582d30b05a591258b224b1a50a46c8930dc53170224c2c449868a1cc545315608401a1080282100304200808401210801c2102704204908408c10812c21022860a56083f600c01101801c420f2e0c14aa107e2420fc1c10d98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (27, 0x582e6e805401c33263616fc6c2b74c0d3a1b0a852c16a3402990892c41126a0224c1270cc9c485dc890b451635f82c6d466858284202c084052242edc58d9ecf103d083ee5342c02304a1090bb8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 0, 3, 1, 1, 0] 5 18 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (26, 0x2b0aa95615b5ac2b8154566aa8aa15615b4ac2b7f58542ea8aadd5159cac29d9545442a8aa25615afac2b1b585402a8ab055159eaa2a8d545676a8aa2d615aeaa2abf4c3e16987b5d30ee6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 3, 1, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 1, 0, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 3, 1, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 1, 0, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (5, 0x600fedbe25b974ea1ad807b590be6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0161
