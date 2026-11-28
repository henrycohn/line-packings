module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle8.Block0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle8

theorem a0 : GoodAt (mkPar 12 8) tab12 [0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g0 ⟨trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 12 8) tab12 [1, 0] :=
  good_split _ _ 300 _ 4 14 Block0000.g1 ⟨trivial, trivial, trivial, a0, trivial⟩

theorem a2 : GoodAt (mkPar 12 8) tab12 [0] :=
  good_split _ _ 300 _ 2 1 Block0000.g2 ⟨a1, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 12 8) tab12 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g3 ⟨trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 12 8) tab12 [1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g4 ⟨trivial, a3, trivial⟩

theorem a5 : GoodAt (mkPar 12 8) tab12 [2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0000.g5 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 12 8) tab12 [0, 1] :=
  good_split _ _ 300 _ 3 1 Block0000.g6 ⟨a5, a4, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 12 8) tab12 [0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g7 ⟨trivial, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 12 8) tab12 [3, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g8 ⟨trivial, a7, trivial⟩

theorem a9 : GoodAt (mkPar 12 8) tab12 [0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g9 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 12 8) tab12 [4, 1] :=
  good_split _ _ 300 _ 7 126 Block0000.g10 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9, trivial⟩

theorem a11 : GoodAt (mkPar 12 8) tab12 [1] :=
  good_split _ _ 300 _ 5 6 Block0000.g11 ⟨a10, a8, trivial, trivial, a6, trivial⟩

theorem a12 : GoodAt (mkPar 12 8) tab12 [] :=
  good_split _ _ 300 _ 2 0 Block0000.g12 ⟨a11, a2, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 12 8) tab12 (root (mkPar 12 8)) :=
  good_root _ _ a12

end LinePackings.Census.PackedDisk.Order12.Cycle8
