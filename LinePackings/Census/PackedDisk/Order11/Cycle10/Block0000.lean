module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 10-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle10.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 11 10) tab11 300 [] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle10.Block0000
