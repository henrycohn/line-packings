module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0018

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g720 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 0, 8, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g721 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 0, 8, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g722 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 0, 8, 6, 4, 1] 9 511 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x4d48c9b86bbc0c0f68d740abad8c01224d75b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g723 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 8, 6, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g724 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 7, 8, 6, 4, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (7, 0x79e57a28698b080a0b86c2f24097571804209979e57a28698b080a099ab8699b0c022ad1f68d8dcefa2a6c20048f5b42ae4dbc069ab8c0768d2beed920f1a2840f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g725 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 8, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g726 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 8, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g727 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 8, 8, 6, 4, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xaae76719b040804a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g728 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 8, 8, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g729 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 8, 8, 6, 4, 1] 5 23 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xbc8efa2840232292099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g730 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 8, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g731 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 9, 8, 6, 4, 1] 7 127 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xab2767197040804a099a99d69b0698a8802099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g732 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 8, 9, 8, 6, 4, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x2c2ed920efa2840f68d2a24dbc06bab8c0768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g733 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 9, 8, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g734 : ∃ w, groupOk (mkPar 12 6) tab12 300 [9, 8, 6, 4, 1] 10 766 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x1224dbc0abab8c0768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g735 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 6, 4, 1] 10 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g736 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g737 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1] 7 12 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g738 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g739 : ∃ w, groupOk (mkPar 12 6) tab12 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0018
