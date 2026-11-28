module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle6.Block0001

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40 : ∃ w, groupOk (mkPar 11 6) tab11 300 [1, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g41 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43 : ∃ w, groupOk (mkPar 11 6) tab11 300 [3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44 : ∃ w, groupOk (mkPar 11 6) tab11 300 [4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g45 : ∃ w, groupOk (mkPar 11 6) tab11 300 [1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47 : ∃ w, groupOk (mkPar 11 6) tab11 300 [3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49 : ∃ w, groupOk (mkPar 11 6) tab11 300 [1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50 : ∃ w, groupOk (mkPar 11 6) tab11 300 [2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52 : ∃ w, groupOk (mkPar 11 6) tab11 300 [2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54 : ∃ w, groupOk (mkPar 11 6) tab11 300 [5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55 : ∃ w, groupOk (mkPar 11 6) tab11 300 [6, 3, 0, 4, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56 : ∃ w, groupOk (mkPar 11 6) tab11 300 [3, 0, 4, 1] 7 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g57 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g58 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59 : ∃ w, groupOk (mkPar 11 6) tab11 300 [4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60 : ∃ w, groupOk (mkPar 11 6) tab11 300 [2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g61 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 5, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62 : ∃ w, groupOk (mkPar 11 6) tab11 300 [5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64 : ∃ w, groupOk (mkPar 11 6) tab11 300 [0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65 : ∃ w, groupOk (mkPar 11 6) tab11 300 [7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66 : ∃ w, groupOk (mkPar 11 6) tab11 300 [8, 6, 4, 1] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g67 : ∃ w, groupOk (mkPar 11 6) tab11 300 [6, 4, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68 : ∃ w, groupOk (mkPar 11 6) tab11 300 [4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69 : ∃ w, groupOk (mkPar 11 6) tab11 300 [1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70 : ∃ w, groupOk (mkPar 11 6) tab11 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle6.Block0001
