module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0015

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g600 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g601 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g602 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g603 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 9, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xb326e5113581802f68d4cd848dcc012a8ff5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g604 : ∃ w, groupOk (mkPar 12 6) tab12 300 [9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g605 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 6, 3, 0, 4, 1] 11 1535 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g606 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 3, 0, 4, 1] 9 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g607 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g608 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g609 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g610 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g611 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x6968f920f1b2840f68e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g612 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 4, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g613 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 4, 4, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xaae17719b240804f68db164d820efa2840f5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g614 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g615 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0xa28977c40664d2375b448e369b0efa2880768d48d759b8adbc0c0f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g616 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 4, 4, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x6957794069ab8c0768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g617 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g618 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 4, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g619 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 4, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g620 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g621 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g622 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g623 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g624 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g625 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 4, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g626 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g627 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g628 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g629 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g630 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 5, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g631 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g632 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g633 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g634 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g635 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g636 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g637 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 5, 4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g638 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 5, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g639 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0015
