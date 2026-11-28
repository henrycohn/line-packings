module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2113

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 3, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 2, 0, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 5, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 2, 0, 5, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2113
