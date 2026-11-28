module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order8

/-! # Disk census for 8 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order8.Cycle5.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 8 5) tab8 300 [] 2 3 w = true :=
  ⟨unpackHints 5 7 48 [
      (10, 0x2b5077a840cf791476a0404f611477a0404f3bd456a0404f79d434b080cf595a77a040cf6a0477a880cf624877a8404f72ca76a040cf339656a040cf)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order8.Cycle5.Block0000
