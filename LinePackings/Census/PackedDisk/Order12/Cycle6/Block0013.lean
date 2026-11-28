module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0013

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g520 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g521 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g522 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g523 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g524 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g525 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x48e6eb32b03008af68daadc6b41840091275b4b45935113571802f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g526 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g527 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 0, 4, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g528 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g529 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g530 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g531 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g532 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g533 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g534 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g535 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g536 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g537 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g538 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g539 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g540 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g541 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 2, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g542 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g543 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g544 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g545 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g546 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g547 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 2, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g548 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g549 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g550 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g551 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g552 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g553 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g554 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 3, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g555 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g556 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g557 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g558 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g559 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0013
