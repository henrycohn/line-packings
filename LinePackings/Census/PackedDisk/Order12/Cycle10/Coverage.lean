module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle10.Block0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle10

theorem a0 : GoodAt (mkPar 12 10) tab12 [] :=
  good_split _ _ 300 _ 2 3 Block0000.g0 ⟨trivial, trivial, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 12 10) tab12 (root (mkPar 12 10)) :=
  good_root _ _ a0

end LinePackings.Census.PackedDisk.Order12.Cycle10
