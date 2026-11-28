module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1187

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 8, 6, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 8, 6, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0xa17a98899b98a171100a15ba0877c94c9afb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 8, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 6, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 8, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 8, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 8, 6, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1187
