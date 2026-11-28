module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle6.Block0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle6

theorem a0 : GoodAt (mkPar 10 6) tab10 [1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 10 6) tab10 [0] :=
  good_split _ _ 300 _ 2 1 Block0000.g1 ⟨a0, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 10 6) tab10 [0, 1] :=
  good_split _ _ 300 _ 3 7 Block0000.g2 ⟨trivial, trivial, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 10 6) tab10 [0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g3 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 10 6) tab10 [4, 1] :=
  good_split _ _ 300 _ 7 126 Block0000.g4 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3, trivial⟩

theorem a5 : GoodAt (mkPar 10 6) tab10 [1] :=
  good_split _ _ 300 _ 5 14 Block0000.g5 ⟨a4, trivial, trivial, trivial, a2, trivial⟩

theorem a6 : GoodAt (mkPar 10 6) tab10 [] :=
  good_split _ _ 300 _ 2 0 Block0000.g6 ⟨a5, a1, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 10 6) tab10 (root (mkPar 10 6)) :=
  good_root _ _ a6

end LinePackings.Census.PackedDisk.Order10.Cycle6
