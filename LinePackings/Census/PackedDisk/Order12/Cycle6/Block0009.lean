module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0009

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g360 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 4, 2, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g361 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g362 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g363 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g364 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 4, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g365 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g366 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g367 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g368 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g369 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g370 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g371 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g372 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g373 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g374 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g375 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g376 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g377 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g378 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g379 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g380 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 3, 0, 5, 2, 0, 1] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g381 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 5, 2, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g382 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g383 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 4, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g384 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g385 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g386 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g387 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 6, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g388 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g389 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g390 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g391 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 6, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g392 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g393 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g394 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g395 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g396 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 3, 0, 6, 5, 2, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g397 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 6, 5, 2, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g398 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g399 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0009
