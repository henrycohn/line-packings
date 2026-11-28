module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1365

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 8 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1365
