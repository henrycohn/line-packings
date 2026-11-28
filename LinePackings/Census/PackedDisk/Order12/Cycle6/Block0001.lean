module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0001

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 3, 1, 0, 0, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xab92c990f1b2840768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g41 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 3, 1, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 1, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 1, 0, 0, 1, 0] 7 126 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x7a24db8ab03008a768d2c9b7821c600954768daaece34c4023229a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g45 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g57 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g58 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g61 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 1, 0, 1, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x48e6e658c022a91f68db4593229c600914f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0] 4 7 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xbc9af408f1a2880f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g67 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x75669610f1b2840768d7964d450c012ad1768d79e9754440232692099a3e27b293361002f68dbc669612ae3004af5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 3, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x85db2408efa2880f68d8d8efa29b240804768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 3, 1, 0, 1, 0] 7 126 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xb326e22a0600914f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x64d36890efa2840768d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0001
