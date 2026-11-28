module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1108

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 1, 0, 1, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 1, 0, 1, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 1, 0, 1, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 1, 1, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 1, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 4, 1, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 5, 4, 1, 0, 1, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 1, 1, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 1, 0, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 4, 1, 0, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 1, 1, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1108
