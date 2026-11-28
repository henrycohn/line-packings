module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0160

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x8c48d18854aef8634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0160
