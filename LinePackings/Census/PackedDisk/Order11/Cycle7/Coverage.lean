module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle7.Block0000

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle7

theorem a0 : GoodAt (mkPar 11 7) tab11 [1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 11 7) tab11 [0] :=
  good_split _ _ 300 _ 2 1 Block0000.g1 ⟨a0, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 11 7) tab11 [1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g2 ⟨trivial, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 11 7) tab11 [2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0000.g3 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 11 7) tab11 [0, 1] :=
  good_split _ _ 300 _ 3 1 Block0000.g4 ⟨a3, a2, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 11 7) tab11 [3, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g5 ⟨trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 11 7) tab11 [0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g6 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 11 7) tab11 [4, 1] :=
  good_split _ _ 300 _ 7 126 Block0000.g7 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6, trivial⟩

theorem a8 : GoodAt (mkPar 11 7) tab11 [1] :=
  good_split _ _ 300 _ 5 6 Block0000.g8 ⟨a7, a5, trivial, trivial, a4, trivial⟩

theorem a9 : GoodAt (mkPar 11 7) tab11 [] :=
  good_split _ _ 300 _ 2 0 Block0000.g9 ⟨a8, a1, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 11 7) tab11 (root (mkPar 11 7)) :=
  good_root _ _ a9

end LinePackings.Census.PackedDisk.Order11.Cycle7
