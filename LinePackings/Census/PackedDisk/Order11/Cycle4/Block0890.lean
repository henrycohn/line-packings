module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0890

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 4, 5, 5, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 1, 4, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 1, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 1, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 1, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 0, 1, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 1, 4, 5, 5, 2, 1] 6 39 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 1, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 1, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 1, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 1, 4, 5, 5, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 1, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 4, 5, 5, 2, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0890
