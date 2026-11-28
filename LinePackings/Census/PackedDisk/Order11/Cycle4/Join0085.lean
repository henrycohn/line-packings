module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0340
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0341
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0342
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0343
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0084

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a13600 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13600 ⟨trivial, a13599, trivial⟩

theorem a13601 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0340.g13601 ⟨trivial, a13600, trivial, trivial, trivial⟩

theorem a13602 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0340.g13602 ⟨a13601, trivial, trivial⟩

theorem a13603 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13603 ⟨trivial, trivial, trivial, trivial⟩

theorem a13604 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13604 ⟨trivial, a13603, trivial⟩

theorem a13605 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0340.g13605 ⟨trivial, a13604, trivial, trivial, trivial, trivial⟩

theorem a13606 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0340.g13606 ⟨a13605, a13602, trivial⟩

theorem a13607 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13607 ⟨trivial, a13606, trivial⟩

theorem a13608 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13609 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0340.g13609 ⟨a13608, a13607, trivial, trivial⟩

theorem a13610 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13610 ⟨trivial, trivial, trivial, trivial⟩

theorem a13611 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0340.g13611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13610, trivial⟩

theorem a13612 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0340.g13612 ⟨a13611, trivial, trivial, trivial, trivial⟩

theorem a13613 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13614 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0340.g13614 ⟨a13613, a13612, trivial⟩

theorem a13615 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13615 ⟨trivial, a13614, trivial⟩

theorem a13616 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13617 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0340.g13617 ⟨trivial, trivial, a13616, trivial⟩

theorem a13618 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13618 ⟨trivial, a13617, trivial⟩

theorem a13619 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0340.g13619 ⟨trivial, a13618, trivial, trivial, trivial, trivial, trivial⟩

theorem a13620 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0340.g13620 ⟨a13619, a13615, trivial, trivial, trivial, trivial⟩

theorem a13621 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0340.g13621 ⟨a13620, trivial, trivial⟩

theorem a13622 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13622 ⟨trivial, trivial, trivial, trivial⟩

theorem a13623 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0340.g13623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13624 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0340.g13624 ⟨a13623, trivial, trivial, trivial, trivial⟩

theorem a13625 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13626 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0340.g13626 ⟨a13625, a13624, trivial⟩

theorem a13627 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13627 ⟨trivial, a13626, trivial⟩

theorem a13628 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13629 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13629 ⟨trivial, a13628, trivial⟩

theorem a13630 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13631 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0340.g13631 ⟨trivial, trivial, a13630, trivial⟩

theorem a13632 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13632 ⟨trivial, a13631, trivial⟩

theorem a13633 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0340.g13633 ⟨trivial, a13632, trivial, trivial, trivial, trivial, trivial, a13629, trivial⟩

theorem a13634 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0340.g13634 ⟨a13633, a13627, trivial, trivial, trivial⟩

theorem a13635 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13635 ⟨trivial, a13634, trivial⟩

theorem a13636 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13637 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13638 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13638 ⟨trivial, a13637, trivial⟩

theorem a13639 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13639 ⟨trivial, a13638, trivial⟩

theorem a13640 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0341.g13640 ⟨trivial, a13639, trivial, trivial, trivial, trivial⟩

theorem a13641 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13641 ⟨trivial, a13640, trivial⟩

theorem a13642 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0341.g13642 ⟨trivial, a13641, trivial, trivial, trivial, trivial, a13636, trivial⟩

theorem a13643 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0341.g13643 ⟨a13642, a13635, a13622, trivial, trivial, trivial⟩

theorem a13644 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0341.g13644 ⟨a13643, a13621, trivial⟩

theorem a13645 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13646 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0341.g13646 ⟨a13645, trivial, trivial, trivial⟩

theorem a13647 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13648 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0341.g13648 ⟨a13647, a13646, trivial⟩

theorem a13649 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13649 ⟨trivial, a13648, trivial⟩

theorem a13650 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13650 ⟨trivial, a13649, trivial⟩

theorem a13651 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13652 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0341.g13652 ⟨trivial, trivial, a13651, trivial⟩

theorem a13653 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13653 ⟨trivial, a13652, trivial⟩

theorem a13654 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13654 ⟨trivial, a13653, trivial⟩

theorem a13655 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0341.g13655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13656 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0341.g13656 ⟨a13655, trivial, trivial, trivial⟩

theorem a13657 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13657 ⟨trivial, a13656, trivial⟩

theorem a13658 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13658 ⟨trivial, a13657, trivial⟩

theorem a13659 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0341.g13659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13660 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0341.g13660 ⟨a13659, a13658, a13654, trivial, trivial, trivial, trivial⟩

theorem a13661 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0341.g13661 ⟨a13660, a13650, trivial, trivial⟩

theorem a13662 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0341.g13662 ⟨trivial, trivial, trivial⟩

theorem a13663 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13663 ⟨trivial, a13662, trivial⟩

theorem a13664 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0341.g13664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13665 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0341.g13665 ⟨a13664, a13663, trivial, trivial⟩

theorem a13666 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13666 ⟨trivial, a13665, trivial⟩

theorem a13667 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13667 ⟨trivial, a13666, trivial⟩

theorem a13668 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0341.g13668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13669 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0341.g13669 ⟨a13668, trivial, trivial, trivial⟩

theorem a13670 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13670 ⟨trivial, a13669, trivial⟩

theorem a13671 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13671 ⟨trivial, a13670, trivial⟩

theorem a13672 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0341.g13672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13673 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0341.g13673 ⟨a13672, a13671, trivial, trivial, trivial⟩

theorem a13674 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13674 ⟨trivial, a13673, trivial⟩

theorem a13675 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0341.g13675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13676 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13676 ⟨trivial, a13675, trivial⟩

theorem a13677 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13677 ⟨trivial, a13676, trivial⟩

theorem a13678 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0341.g13678 ⟨trivial, trivial, a13677, trivial, trivial, trivial, trivial, trivial⟩

theorem a13679 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0341.g13679 ⟨a13678, a13674, a13667, trivial, trivial, trivial⟩

theorem a13680 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0342.g13680 ⟨a13679, a13661, trivial⟩

theorem a13681 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13681 ⟨trivial, a13680, trivial⟩

theorem a13682 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0342.g13682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13683 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0342.g13683 ⟨a13682, trivial, trivial, trivial⟩

theorem a13684 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0342.g13684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13685 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0342.g13685 ⟨a13684, a13683, trivial⟩

theorem a13686 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0342.g13686 ⟨trivial, trivial, trivial⟩

theorem a13687 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13687 ⟨trivial, a13686, trivial⟩

theorem a13688 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0342.g13688 ⟨trivial, a13687, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13689 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0342.g13689 ⟨a13688, trivial, trivial, trivial⟩

theorem a13690 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0342.g13690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13691 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0342.g13691 ⟨a13690, trivial, trivial, trivial⟩

theorem a13692 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13692 ⟨trivial, a13691, trivial⟩

theorem a13693 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0342.g13693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13694 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13694 ⟨trivial, a13693, trivial⟩

theorem a13695 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0342.g13695 ⟨trivial, a13694, trivial, trivial, trivial, trivial, trivial⟩

theorem a13696 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0342.g13696 ⟨a13695, a13692, a13689, trivial⟩

theorem a13697 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13697 ⟨trivial, a13696, trivial⟩

theorem a13698 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0342.g13698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13699 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13699 ⟨trivial, a13698, trivial⟩

theorem a13700 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0342.g13700 ⟨trivial, a13699, trivial, trivial, trivial⟩

theorem a13701 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13701 ⟨trivial, a13700, trivial⟩

theorem a13702 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0342.g13702 ⟨trivial, a13701, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13703 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0342.g13703 ⟨a13702, a13697, trivial, trivial, a13685, trivial⟩

theorem a13704 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0342.g13704 ⟨a13703, a13681, a13644, trivial⟩

theorem a13705 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0342.g13705 ⟨trivial, trivial, trivial⟩

theorem a13706 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0342.g13706 ⟨trivial, trivial, a13705, trivial⟩

theorem a13707 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13707 ⟨trivial, a13706, trivial⟩

theorem a13708 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0342.g13708 ⟨a13707, a13704, trivial⟩

theorem a13709 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0342.g13709 ⟨trivial, trivial, trivial⟩

theorem a13710 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0342.g13710 ⟨trivial, a13709, trivial, trivial, trivial, trivial, trivial⟩

theorem a13711 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0342.g13711 ⟨a13710, trivial, trivial⟩

theorem a13712 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0342.g13712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13713 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13713 ⟨trivial, a13712, trivial⟩

theorem a13714 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0342.g13714 ⟨trivial, a13713, trivial, trivial, trivial, trivial⟩

theorem a13715 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0342.g13715 ⟨a13714, a13711, trivial⟩

theorem a13716 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0342.g13716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13717 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13717 ⟨trivial, a13716, trivial⟩

theorem a13718 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13718 ⟨trivial, a13717, trivial⟩

theorem a13719 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13719 ⟨trivial, a13718, trivial⟩

theorem a13720 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13720 ⟨trivial, trivial, trivial, trivial⟩

theorem a13721 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13721 ⟨trivial, a13720, trivial⟩

theorem a13722 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13722 ⟨trivial, a13721, trivial⟩

theorem a13723 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0343.g13723 ⟨trivial, trivial, a13722, trivial, trivial, trivial, trivial, trivial⟩

theorem a13724 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0343.g13724 ⟨a13723, a13719, trivial, trivial⟩

theorem a13725 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0343.g13725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13726 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0343.g13726 ⟨a13725, a13724, trivial⟩

theorem a13727 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13727 ⟨trivial, a13726, trivial⟩

theorem a13728 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13728 ⟨trivial, trivial, trivial, trivial⟩

theorem a13729 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13729 ⟨trivial, a13728, trivial⟩

theorem a13730 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0343.g13730 ⟨trivial, a13729, trivial, trivial, trivial, trivial, trivial⟩

theorem a13731 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0343.g13731 ⟨a13730, a13727, trivial, a13715, trivial⟩

theorem a13732 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0343.g13732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13733 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0343.g13733 ⟨a13732, trivial, trivial, trivial⟩

theorem a13734 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13735 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13735 ⟨trivial, a13734, trivial⟩

theorem a13736 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13736 ⟨trivial, a13735, trivial⟩

theorem a13737 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0343.g13737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13738 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0343.g13738 ⟨a13737, a13736, trivial, trivial⟩

theorem a13739 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13739 ⟨trivial, a13738, trivial⟩

theorem a13740 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13741 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13741 ⟨trivial, a13740, trivial⟩

theorem a13742 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0343.g13742 ⟨trivial, a13741, trivial, trivial, trivial, trivial, trivial⟩

theorem a13743 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0343.g13743 ⟨a13742, a13739, trivial, a13733, trivial⟩

theorem a13744 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0343.g13744 ⟨a13743, trivial⟩

theorem a13745 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0343.g13745 ⟨trivial, a13744, trivial, trivial⟩

theorem a13746 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0343.g13746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13747 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0343.g13747 ⟨a13746, trivial, trivial, trivial⟩

theorem a13748 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13748 ⟨trivial, trivial, trivial, trivial⟩

theorem a13749 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13749 ⟨trivial, a13748, trivial⟩

theorem a13750 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0343.g13750 ⟨trivial, a13749, trivial, trivial, trivial, trivial⟩

theorem a13751 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13751 ⟨trivial, a13750, trivial⟩

theorem a13752 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0343.g13752 ⟨trivial, a13751, trivial, trivial, trivial, trivial, trivial⟩

theorem a13753 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0343.g13753 ⟨a13752, trivial, a13747, trivial⟩

theorem a13754 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13755 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13755 ⟨trivial, a13754, trivial⟩

theorem a13756 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13756 ⟨trivial, a13755, trivial⟩

theorem a13757 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13757 ⟨trivial, a13756, trivial⟩

theorem a13758 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0343.g13758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13759 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0343.g13759 ⟨a13758, a13757, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
