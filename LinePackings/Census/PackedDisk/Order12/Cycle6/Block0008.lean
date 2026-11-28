module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0008

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g320 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g321 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g322 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g323 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g324 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g325 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g326 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 6, 2, 0, 2, 0, 1] 11 2047 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g327 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 2, 0, 2, 0, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g328 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g329 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g330 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 3, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g331 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g332 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g333 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g334 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g335 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g336 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g337 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g338 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g339 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g340 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g341 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g342 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g343 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g344 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g345 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g346 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g347 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g348 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g349 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g350 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g351 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g352 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g353 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g354 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g355 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g356 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g357 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g358 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g359 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 5, 2, 0, 4, 2, 0, 1] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0008
