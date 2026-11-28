module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0708

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 1, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 3, 4, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 3, 4, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 3, 4, 3, 1, 0] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 1, 0, 0, 0, 4, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0708
