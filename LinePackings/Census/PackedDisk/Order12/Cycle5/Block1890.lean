module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1890

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 3, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 4, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 4, 3, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 4, 3, 0, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 4, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 4, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 3, 0, 4, 1] 9 383 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 3, 0, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 3, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 4, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 4, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 4, 3, 0, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 4, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 4, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 4, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1890
