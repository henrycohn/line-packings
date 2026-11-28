module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1762

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 7, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (21, 0x1224fb900bac0cc1da41224fb900bac0cc1ca81224fb900bac0cc1b3e1224fb900bac0cc1da51224fb900bac0cc1cab1224fb900bac0cc1b3f12217a900b9b8cc16c912217a900b9b8cc149212217a900b9b8cc135d1224fb900bac0cc1da31224fb900bac0cc1ca11224fb900bac0cc1b3d12217a900b9b8cc16ca12217a900b9b8cc149812217a900b9b8cc135f12217a900b9b8cc1495532d3880877d1020d51552f1780876c9020b0f01191ba0555b8d2b76babe48136e0341659aec532d3880877d1020d4f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 7, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 6, 5, 2, 0, 0, 4, 1] 5 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (10, 0x1224fb900bac0cc1d9954ad5780834c58692551224fb900bac0cc1afb1224fb900bac0cc1b311224fb900bac0cc1d9a552ef880834cd869a001224fb900bac0cc1b3412217a900b9b8cc16aa12217a900b9b8cc141012217a900b9b8cc133f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 2, 0, 0, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1762
