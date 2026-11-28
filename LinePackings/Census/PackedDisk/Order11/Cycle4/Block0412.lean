module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0412

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16480 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 1, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16481 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16482 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16483 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16484 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 1, 2, 1, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16485 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16486 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16487 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16488 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 1, 2, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16489 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 1, 2, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16490 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16491 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 0, 1, 2, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16492 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 1, 2, 1, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16493 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 2, 1, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16494 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16495 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 2, 0, 1, 2, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16496 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 0, 1, 2, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16497 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 1, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16498 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 1, 2, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16499 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 1, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16500 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16501 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 1, 2, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16502 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 1, 2, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16503 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16504 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16505 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16506 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16507 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16508 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 2, 0, 1, 2, 1, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16509 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16510 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 1, 2, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16511 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16512 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 1, 2, 1, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16513 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 2, 1, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16514 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16515 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16516 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16517 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16518 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16519 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0412
