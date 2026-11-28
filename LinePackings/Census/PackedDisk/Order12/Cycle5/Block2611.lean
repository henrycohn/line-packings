module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2611

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 0, 7, 7, 7, 6, 4, 1] 10 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 7, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1] 8 28 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1] 8 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1] 7 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2611
