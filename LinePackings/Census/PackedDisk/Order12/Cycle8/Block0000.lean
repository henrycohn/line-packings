module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 8-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle8.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1 : ∃ w, groupOk (mkPar 12 8) tab12 300 [1, 0] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4 : ∃ w, groupOk (mkPar 12 8) tab12 300 [1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5 : ∃ w, groupOk (mkPar 12 8) tab12 300 [2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8 : ∃ w, groupOk (mkPar 12 8) tab12 300 [3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9 : ∃ w, groupOk (mkPar 12 8) tab12 300 [0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10 : ∃ w, groupOk (mkPar 12 8) tab12 300 [4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11 : ∃ w, groupOk (mkPar 12 8) tab12 300 [1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12 : ∃ w, groupOk (mkPar 12 8) tab12 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle8.Block0000
