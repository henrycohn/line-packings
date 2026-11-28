module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order8

/-! # Disk census for 8 lines and a 8-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order8.Cycle8.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 8 8) tab8 300 [] 1 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order8.Cycle8.Block0000
