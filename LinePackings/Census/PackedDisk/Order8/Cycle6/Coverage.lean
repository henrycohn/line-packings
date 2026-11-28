module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order8
public import LinePackings.Census.PackedDisk.Order8.Cycle6.Block0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order8.Cycle6

theorem a0 : GoodAt (mkPar 8 6) tab8 [] :=
  good_split _ _ 300 _ 2 3 Block0000.g0 ⟨trivial, trivial, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 8 6) tab8 (root (mkPar 8 6)) :=
  good_root _ _ a0

end LinePackings.Census.PackedDisk.Order8.Cycle6
