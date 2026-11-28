module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0340
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0341
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0342
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0343
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0084

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a13600 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0340.g13600 ⟨trivial, a13599, trivial⟩

theorem a13601 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0340.g13601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13602 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0340.g13602 ⟨a13601, a13600, trivial, trivial, a13598, trivial⟩

theorem a13603 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13603 ⟨a13602, a13597, trivial⟩

theorem a13604 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0340.g13604 ⟨trivial, a13603, trivial⟩

theorem a13605 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0340.g13605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13606 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0340.g13606 ⟨a13605, a13604, trivial, trivial⟩

theorem a13607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13607 ⟨trivial, trivial, trivial⟩

theorem a13608 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0340.g13608 ⟨a13607, trivial⟩

theorem a13609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0340.g13609 ⟨a13608, trivial, trivial, trivial⟩

theorem a13610 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0340.g13610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13611 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0340.g13611 ⟨a13610, trivial⟩

theorem a13612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0340.g13612 ⟨trivial, a13611, trivial, trivial, trivial⟩

theorem a13613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13613 ⟨a13612, a13609, trivial⟩

theorem a13614 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0340.g13614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13615 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0340.g13615 ⟨a13614, trivial⟩

theorem a13616 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0340.g13616 ⟨trivial, a13615, trivial, trivial, trivial, trivial⟩

theorem a13617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0340.g13617 ⟨a13616, trivial, trivial, trivial⟩

theorem a13618 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13618 ⟨a13617, a13613, trivial⟩

theorem a13619 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13619 ⟨trivial, trivial, trivial⟩

theorem a13620 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13620 ⟨trivial, trivial, trivial⟩

theorem a13621 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0340.g13621 ⟨trivial, a13620, trivial, trivial⟩

theorem a13622 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0340.g13622 ⟨trivial, a13621, trivial⟩

theorem a13623 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0340.g13623 ⟨trivial, a13622, trivial, trivial, trivial, a13619, trivial⟩

theorem a13624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0340.g13624 ⟨a13623, trivial, trivial, trivial⟩

theorem a13625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13625 ⟨a13624, a13618, trivial⟩

theorem a13626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13626 ⟨trivial, trivial, trivial⟩

theorem a13627 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0340.g13627 ⟨trivial, trivial, trivial, trivial⟩

theorem a13628 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0340.g13628 ⟨trivial, a13627, trivial⟩

theorem a13629 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0340.g13629 ⟨trivial, a13628, trivial, trivial, trivial, trivial, trivial⟩

theorem a13630 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0340.g13630 ⟨a13629, trivial, trivial, a13626, trivial⟩

theorem a13631 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13631 ⟨a13630, a13625, trivial⟩

theorem a13632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13632 ⟨trivial, trivial, trivial⟩

theorem a13633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0340.g13633 ⟨trivial, a13632, trivial⟩

theorem a13634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0340.g13634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0340.g13635 ⟨a13634, a13633, trivial⟩

theorem a13636 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0340.g13636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0340.g13637 ⟨a13636, trivial, a13635, trivial⟩

theorem a13638 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0340.g13638 ⟨trivial, trivial, trivial⟩

theorem a13639 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0340.g13639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13640 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0341.g13640 ⟨a13639, a13638, trivial⟩

theorem a13641 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13641 ⟨trivial, a13640, trivial⟩

theorem a13642 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0341.g13642 ⟨trivial, trivial, trivial, trivial⟩

theorem a13643 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0341.g13643 ⟨trivial, trivial, trivial, a13642, trivial⟩

theorem a13644 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0341.g13644 ⟨trivial, trivial, trivial, trivial⟩

theorem a13645 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13645 ⟨trivial, a13644, trivial⟩

theorem a13646 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0341.g13646 ⟨trivial, a13645, trivial, trivial, trivial, trivial, trivial, a13643, trivial⟩

theorem a13647 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0341.g13647 ⟨a13646, a13641, trivial, trivial, a13637, trivial⟩

theorem a13648 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0341.g13648 ⟨a13647, a13631, trivial⟩

theorem a13649 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0341.g13649 ⟨trivial, trivial, trivial⟩

theorem a13650 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13650 ⟨trivial, a13649, trivial⟩

theorem a13651 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0341.g13651 ⟨a13650, a13648, trivial⟩

theorem a13652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0341.g13652 ⟨trivial, trivial, trivial, trivial⟩

theorem a13653 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0341.g13653 ⟨a13652, trivial⟩

theorem a13654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0341.g13654 ⟨trivial, a13653, trivial, trivial, trivial⟩

theorem a13655 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0341.g13655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0341.g13656 ⟨a13655, a13654, trivial⟩

theorem a13657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13657 ⟨trivial, a13656, trivial⟩

theorem a13658 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13658 ⟨trivial, a13657, trivial⟩

theorem a13659 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13659 ⟨trivial, a13658, trivial⟩

theorem a13660 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0341.g13660 ⟨trivial, trivial, trivial⟩

theorem a13661 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13661 ⟨trivial, a13660, trivial⟩

theorem a13662 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13662 ⟨trivial, a13661, trivial⟩

theorem a13663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13663 ⟨trivial, a13662, trivial⟩

theorem a13664 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13664 ⟨trivial, a13663, trivial⟩

theorem a13665 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0341.g13665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13666 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0341.g13666 ⟨a13665, a13664, a13659, trivial⟩

theorem a13667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0341.g13667 ⟨trivial, trivial, trivial, trivial⟩

theorem a13668 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13668 ⟨trivial, a13667, trivial⟩

theorem a13669 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0341.g13669 ⟨a13668, trivial⟩

theorem a13670 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0341.g13670 ⟨trivial, a13669, trivial, trivial⟩

theorem a13671 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13671 ⟨trivial, a13670, trivial⟩

theorem a13672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0341.g13672 ⟨trivial, trivial, trivial⟩

theorem a13673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0341.g13673 ⟨trivial, trivial, trivial⟩

theorem a13674 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0341.g13674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13675 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0341.g13675 ⟨a13674, a13673, a13672, trivial⟩

theorem a13676 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0341.g13676 ⟨trivial, a13675, trivial⟩

theorem a13677 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0341.g13677 ⟨trivial, a13676, trivial, trivial⟩

theorem a13678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0341.g13678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0341.g13679 ⟨trivial, trivial, a13678, trivial⟩

theorem a13680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13680 ⟨trivial, a13679, trivial⟩

theorem a13681 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0342.g13681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13682 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0342.g13682 ⟨a13681, a13680, trivial⟩

theorem a13683 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0342.g13683 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13684 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0342.g13684 ⟨a13683, a13682, trivial⟩

theorem a13685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0342.g13685 ⟨trivial, trivial, trivial⟩

theorem a13686 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13686 ⟨trivial, a13685, trivial⟩

theorem a13687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13687 ⟨trivial, a13686, trivial⟩

theorem a13688 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13688 ⟨trivial, a13687, trivial⟩

theorem a13689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0342.g13689 ⟨trivial, trivial, trivial, trivial⟩

theorem a13690 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0342.g13690 ⟨trivial, trivial, trivial, trivial⟩

theorem a13691 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13691 ⟨trivial, a13690, trivial⟩

theorem a13692 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0342.g13692 ⟨trivial, a13691, trivial, trivial, trivial, a13689, trivial⟩

theorem a13693 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0342.g13693 ⟨a13692, a13688, a13684, trivial⟩

theorem a13694 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13694 ⟨trivial, a13693, trivial⟩

theorem a13695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0342.g13695 ⟨trivial, trivial, trivial⟩

theorem a13696 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0342.g13696 ⟨trivial, trivial, a13695, trivial⟩

theorem a13697 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0342.g13697 ⟨trivial, trivial, trivial, a13696, trivial⟩

theorem a13698 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0342.g13698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13699 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0342.g13699 ⟨a13698, trivial⟩

theorem a13700 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0342.g13700 ⟨trivial, a13699, trivial, trivial⟩

theorem a13701 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0342.g13701 ⟨trivial, trivial, trivial, trivial⟩

theorem a13702 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0342.g13702 ⟨trivial, trivial, trivial, a13701, trivial⟩

theorem a13703 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13703 ⟨trivial, a13702, trivial⟩

theorem a13704 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 174 Block0342.g13704 ⟨trivial, a13703, trivial, a13700, trivial, trivial, trivial, a13697, trivial⟩

theorem a13705 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0342.g13705 ⟨a13704, a13694, trivial, a13677, a13671, trivial, trivial, a13666, trivial⟩

theorem a13706 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0342.g13706 ⟨a13705, a13651, a13606, trivial, trivial, a13593, trivial⟩

theorem a13707 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0342.g13707 ⟨a13706, trivial, trivial⟩

theorem a13708 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0342.g13708 ⟨trivial, trivial, trivial⟩

theorem a13709 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0342.g13709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0342.g13710 ⟨a13709, trivial, a13708, trivial⟩

theorem a13711 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0342.g13711 ⟨trivial, trivial, trivial⟩

theorem a13712 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0342.g13712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0342.g13713 ⟨a13712, trivial, trivial, trivial⟩

theorem a13714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0342.g13714 ⟨a13713, trivial, trivial⟩

theorem a13715 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0342.g13715 ⟨trivial, a13714, trivial⟩

theorem a13716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0342.g13716 ⟨trivial, trivial, trivial, trivial⟩

theorem a13717 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0342.g13717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13718 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0342.g13718 ⟨a13717, trivial, trivial, trivial, a13716, trivial⟩

theorem a13719 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0342.g13719 ⟨a13718, a13715, trivial⟩

theorem a13720 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13720 ⟨trivial, a13719, trivial⟩

theorem a13721 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0343.g13721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0343.g13722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0343.g13723 ⟨a13722, trivial, trivial⟩

theorem a13724 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13724 ⟨trivial, a13723, trivial⟩

theorem a13725 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0343.g13725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13726 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0343.g13726 ⟨a13725, trivial, a13724, trivial⟩

theorem a13727 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13727 ⟨trivial, a13726, trivial⟩

theorem a13728 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0343.g13728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13729 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0343.g13729 ⟨a13728, a13727, trivial, trivial, trivial, trivial, trivial, trivial, a13721, trivial⟩

theorem a13730 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0343.g13730 ⟨a13729, a13720, a13711, trivial, trivial, a13710, trivial⟩

theorem a13731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0343.g13731 ⟨a13730, trivial, trivial⟩

theorem a13732 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0343.g13732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13733 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0343.g13733 ⟨a13732, trivial, trivial⟩

theorem a13734 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13734 ⟨trivial, a13733, trivial⟩

theorem a13735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0343.g13735 ⟨a13734, a13731, trivial⟩

theorem a13736 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0343.g13736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13737 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13737 ⟨trivial, a13736, trivial⟩

theorem a13738 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0343.g13738 ⟨a13737, trivial⟩

theorem a13739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0343.g13739 ⟨a13738, trivial, trivial⟩

theorem a13740 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0343.g13740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13741 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0343.g13741 ⟨a13740, trivial⟩

theorem a13742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0343.g13742 ⟨a13741, trivial, trivial, trivial⟩

theorem a13743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0343.g13743 ⟨a13742, a13739, trivial⟩

theorem a13744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13744 ⟨trivial, a13743, trivial⟩

theorem a13745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13745 ⟨trivial, a13744, trivial⟩

theorem a13746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13746 ⟨trivial, a13745, trivial⟩

theorem a13747 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0343.g13747 ⟨trivial, trivial, trivial⟩

theorem a13748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0343.g13748 ⟨trivial, trivial, a13747, trivial⟩

theorem a13749 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0343.g13749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13750 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0343.g13750 ⟨a13749, trivial, trivial, trivial, a13748, trivial⟩

theorem a13751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0343.g13751 ⟨a13750, a13746, trivial⟩

theorem a13752 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13752 ⟨trivial, a13751, trivial⟩

theorem a13753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0343.g13753 ⟨trivial, trivial, trivial, trivial⟩

theorem a13754 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0343.g13754 ⟨a13753, trivial⟩

theorem a13755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0343.g13755 ⟨a13754, trivial, trivial⟩

theorem a13756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13756 ⟨trivial, a13755, trivial⟩

theorem a13757 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0343.g13757 ⟨a13756, trivial⟩

theorem a13758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13758 ⟨trivial, a13757, trivial⟩

theorem a13759 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0343.g13759 ⟨trivial, a13758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
