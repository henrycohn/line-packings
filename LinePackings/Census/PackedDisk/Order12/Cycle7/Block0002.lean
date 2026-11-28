module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 7-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle7.Block0002

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80 : ∃ w, groupOk (mkPar 12 7) tab12 300 [4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81 : ∃ w, groupOk (mkPar 12 7) tab12 300 [1, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82 : ∃ w, groupOk (mkPar 12 7) tab12 300 [2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83 : ∃ w, groupOk (mkPar 12 7) tab12 300 [0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84 : ∃ w, groupOk (mkPar 12 7) tab12 300 [5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85 : ∃ w, groupOk (mkPar 12 7) tab12 300 [3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86 : ∃ w, groupOk (mkPar 12 7) tab12 300 [0, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87 : ∃ w, groupOk (mkPar 12 7) tab12 300 [0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88 : ∃ w, groupOk (mkPar 12 7) tab12 300 [7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89 : ∃ w, groupOk (mkPar 12 7) tab12 300 [0, 8, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90 : ∃ w, groupOk (mkPar 12 7) tab12 300 [8, 6, 4, 1] 11 2046 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91 : ∃ w, groupOk (mkPar 12 7) tab12 300 [6, 4, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92 : ∃ w, groupOk (mkPar 12 7) tab12 300 [4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93 : ∃ w, groupOk (mkPar 12 7) tab12 300 [1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94 : ∃ w, groupOk (mkPar 12 7) tab12 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle7.Block0002
