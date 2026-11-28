module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0116
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0009
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0015
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0018
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0022
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0023
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0024
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0025
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0026
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0027
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0028

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a4640 : GoodAt (mkPar 11 5) tab11 [0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0116.g4640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4641 : GoodAt (mkPar 11 5) tab11 [6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0116.g4641 ⟨a4640, trivial⟩

theorem a4642 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0116.g4642 ⟨a4641, trivial, trivial, trivial, trivial, trivial, a4639, trivial⟩

theorem a4643 : GoodAt (mkPar 11 5) tab11 [7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0116.g4643 ⟨a4642, trivial⟩

theorem a4644 : GoodAt (mkPar 11 5) tab11 [7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0116.g4644 ⟨a4643, a4636, trivial, trivial, trivial, trivial, trivial, a4612, trivial⟩

theorem a4645 : GoodAt (mkPar 11 5) tab11 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block0116.g4645 ⟨a4644, a4593, a4555, trivial, trivial, trivial, trivial, a4478, trivial⟩

theorem a4646 : GoodAt (mkPar 11 5) tab11 [6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0116.g4646 ⟨a4645, a4415, a4306, a4245, trivial, trivial, trivial, a4117, trivial⟩

theorem a4647 : GoodAt (mkPar 11 5) tab11 [4, 1] :=
  good_split _ _ 300 _ 7 12 Block0116.g4647 ⟨a4646, a3926, a3724, trivial, trivial, a3620, a3618, trivial⟩

theorem a4648 : GoodAt (mkPar 11 5) tab11 [1] :=
  good_split _ _ 300 _ 5 0 Block0116.g4648 ⟨a4647, a3004, a2550, a2546, a2543, trivial⟩

theorem a4649 : GoodAt (mkPar 11 5) tab11 [] :=
  good_split _ _ 300 _ 2 0 Block0116.g4649 ⟨a4648, a1544, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 11 5) tab11 (root (mkPar 11 5)) :=
  good_root _ _ a4649

end LinePackings.Census.PackedDisk.Order11.Cycle5
