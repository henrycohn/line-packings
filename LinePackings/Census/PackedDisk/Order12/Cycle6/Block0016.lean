module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0016

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g640 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g641 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g642 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g643 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g644 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g645 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g646 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g647 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g648 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g649 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g650 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g651 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g652 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g653 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 5, 2, 0, 5, 4, 1] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g654 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 5, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g655 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g656 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g657 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g658 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 5, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g659 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g660 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g661 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g662 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g663 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g664 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g665 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g666 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g667 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g668 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 6, 4, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g669 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g670 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g671 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g672 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g673 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g674 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g675 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g676 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g677 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g678 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g679 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 3, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0016
