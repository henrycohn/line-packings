module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 7-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle7.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 10 7) tab10 300 [] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle7.Block0000
