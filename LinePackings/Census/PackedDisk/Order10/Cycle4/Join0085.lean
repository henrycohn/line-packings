module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0340
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0341
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0342
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0343
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0084

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a13600 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13600 ⟨trivial, trivial, trivial, trivial⟩

theorem a13601 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0340.g13601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13602 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0340.g13602 ⟨a13601, trivial, a13600, trivial⟩

theorem a13603 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13603 ⟨trivial, trivial, trivial, trivial⟩

theorem a13604 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0340.g13604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13605 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0340.g13605 ⟨a13604, trivial, trivial, trivial⟩

theorem a13606 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13606 ⟨trivial, a13605, trivial⟩

theorem a13607 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0340.g13607 ⟨trivial, a13606, a13603, trivial⟩

theorem a13608 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13609 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13610 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13610 ⟨trivial, a13609, trivial⟩

theorem a13611 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0340.g13611 ⟨trivial, a13610, trivial, trivial⟩

theorem a13612 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0340.g13612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13613 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 46 Block0340.g13613 ⟨a13612, trivial, a13611, trivial, trivial, trivial, a13608, trivial⟩

theorem a13614 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0340.g13614 ⟨a13613, a13607, a13602, trivial⟩

theorem a13615 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13615 ⟨trivial, a13614, trivial⟩

theorem a13616 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13616 ⟨trivial, trivial, trivial, trivial⟩

theorem a13617 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0340.g13617 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13618 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13618 ⟨trivial, trivial, trivial, trivial⟩

theorem a13619 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13619 ⟨trivial, a13618, trivial⟩

theorem a13620 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0340.g13620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13621 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0340.g13621 ⟨a13620, a13619, a13617, a13616, trivial⟩

theorem a13622 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13623 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13624 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13625 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13626 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13626 ⟨trivial, a13625, trivial⟩

theorem a13627 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0340.g13627 ⟨trivial, a13626, trivial, a13624, trivial⟩

theorem a13628 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13628 ⟨trivial, a13627, trivial⟩

theorem a13629 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0340.g13629 ⟨trivial, a13628, a13623, trivial⟩

theorem a13630 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13630 ⟨trivial, trivial, trivial, trivial⟩

theorem a13631 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0340.g13631 ⟨trivial, trivial, trivial, trivial⟩

theorem a13632 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13632 ⟨trivial, a13631, trivial⟩

theorem a13633 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0340.g13633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13634 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0340.g13634 ⟨a13633, a13632, trivial, a13630, trivial⟩

theorem a13635 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0340.g13635 ⟨trivial, a13634, trivial⟩

theorem a13636 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0340.g13636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13637 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0340.g13637 ⟨a13636, a13635, a13629, a13622, trivial, trivial, a13621, trivial⟩

theorem a13638 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0340.g13638 ⟨a13637, a13615, a13599, a13583, trivial⟩

theorem a13639 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0340.g13639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13640 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13640 ⟨trivial, a13639, trivial⟩

theorem a13641 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0341.g13641 ⟨a13640, a13638, trivial⟩

theorem a13642 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13643 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0341.g13643 ⟨trivial, a13642, trivial, trivial⟩

theorem a13644 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13645 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block0341.g13645 ⟨trivial, trivial, trivial, a13644, trivial, trivial⟩

theorem a13646 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0341.g13646 ⟨trivial, trivial, trivial, trivial⟩

theorem a13647 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13647 ⟨trivial, a13646, trivial⟩

theorem a13648 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0341.g13648 ⟨trivial, a13647, trivial, trivial, trivial⟩

theorem a13649 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0341.g13649 ⟨trivial, trivial, trivial, trivial⟩

theorem a13650 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13651 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0341.g13651 ⟨trivial, a13650, a13649, trivial⟩

theorem a13652 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13652 ⟨trivial, a13651, trivial⟩

theorem a13653 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0341.g13653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13654 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0341.g13654 ⟨a13653, a13652, a13648, a13645, a13643, trivial⟩

theorem a13655 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13656 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13657 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0341.g13657 ⟨trivial, trivial, a13656, trivial⟩

theorem a13658 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0341.g13658 ⟨trivial, trivial, trivial, trivial⟩

theorem a13659 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13659 ⟨trivial, a13658, trivial⟩

theorem a13660 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0341.g13660 ⟨trivial, a13659, trivial, trivial, trivial⟩

theorem a13661 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13661 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13662 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0341.g13662 ⟨trivial, trivial, trivial, trivial⟩

theorem a13663 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13664 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0341.g13664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13665 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block0341.g13665 ⟨a13664, trivial, a13663, a13662, trivial⟩

theorem a13666 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13666 ⟨trivial, a13665, trivial⟩

theorem a13667 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0341.g13667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13668 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block0341.g13668 ⟨a13667, a13666, trivial, a13661, a13660, trivial⟩

theorem a13669 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13669 ⟨trivial, a13668, trivial⟩

theorem a13670 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0341.g13670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13671 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0341.g13671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13672 : GoodAt (mkPar 10 4) tab10 [7, 7, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0341.g13672 ⟨a13671, trivial⟩

theorem a13673 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0341.g13673 ⟨a13672, trivial, trivial, trivial, trivial, trivial, trivial, a13670, trivial⟩

theorem a13674 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0341.g13674 ⟨a13673, a13669, a13657, a13655, trivial, trivial, trivial, a13654, trivial⟩

theorem a13675 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0341.g13675 ⟨a13674, a13641, a13564, a13558, a13557, trivial⟩

theorem a13676 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0341.g13676 ⟨trivial, trivial, trivial, trivial⟩

theorem a13677 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0341.g13677 ⟨trivial, a13676, trivial⟩

theorem a13678 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0341.g13678 ⟨trivial, a13677, trivial, trivial, trivial⟩

theorem a13679 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0341.g13679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13680 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13680 ⟨trivial, a13679, trivial⟩

theorem a13681 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0342.g13681 ⟨trivial, a13680, trivial, trivial, a13678, trivial⟩

theorem a13682 : GoodAt (mkPar 10 4) tab10 [1, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13682 ⟨trivial, a13681, trivial⟩

theorem a13683 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0342.g13683 ⟨a13682, a13675, trivial⟩

theorem a13684 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13684 ⟨trivial, trivial, trivial, trivial⟩

theorem a13685 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0342.g13685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13686 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0342.g13686 ⟨trivial, trivial, a13685, trivial⟩

theorem a13687 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0342.g13687 ⟨trivial, trivial, trivial⟩

theorem a13688 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0342.g13688 ⟨trivial, a13687, trivial, trivial⟩

theorem a13689 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0342.g13689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13690 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0342.g13690 ⟨a13689, a13688, a13686, trivial⟩

theorem a13691 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13691 ⟨trivial, a13690, trivial⟩

theorem a13692 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0342.g13692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13693 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0342.g13693 ⟨a13692, a13691, a13684, trivial, trivial, trivial⟩

theorem a13694 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0342.g13694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13695 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0342.g13695 ⟨trivial, trivial, a13694, trivial⟩

theorem a13696 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0342.g13696 ⟨trivial, trivial, trivial⟩

theorem a13697 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13697 ⟨trivial, trivial, trivial, trivial⟩

theorem a13698 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0342.g13698 ⟨trivial, a13697, a13696, trivial⟩

theorem a13699 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13699 ⟨trivial, trivial, trivial, trivial⟩

theorem a13700 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13700 ⟨trivial, trivial, trivial, trivial⟩

theorem a13701 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0342.g13701 ⟨trivial, trivial, a13700, trivial⟩

theorem a13702 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13702 ⟨trivial, a13701, trivial⟩

theorem a13703 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0342.g13703 ⟨trivial, a13702, a13699, trivial⟩

theorem a13704 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13704 ⟨trivial, trivial, trivial, trivial⟩

theorem a13705 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0342.g13705 ⟨trivial, trivial, trivial, trivial⟩

theorem a13706 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0342.g13706 ⟨trivial, a13705, a13704, trivial⟩

theorem a13707 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13707 ⟨trivial, a13706, trivial⟩

theorem a13708 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0342.g13708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13709 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0342.g13709 ⟨a13708, a13707, a13703, trivial, a13698, trivial⟩

theorem a13710 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13710 ⟨trivial, a13709, trivial⟩

theorem a13711 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0342.g13711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13712 : GoodAt (mkPar 10 4) tab10 [0, 8, 5, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0342.g13712 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13713 : GoodAt (mkPar 10 4) tab10 [8, 5, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0342.g13713 ⟨a13712, trivial⟩

theorem a13714 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 254 Block0342.g13714 ⟨a13713, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a13711, trivial⟩

theorem a13715 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0342.g13715 ⟨a13714, a13710, a13695, trivial, trivial, a13693, trivial⟩

theorem a13716 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0342.g13716 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13717 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0342.g13717 ⟨trivial, a13716, trivial⟩

theorem a13718 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0342.g13718 ⟨trivial, a13717, trivial, trivial, trivial, trivial⟩

theorem a13719 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0342.g13719 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13720 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13720 ⟨trivial, a13719, trivial⟩

theorem a13721 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0343.g13721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13722 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0343.g13722 ⟨a13721, a13720, trivial, a13718, trivial⟩

theorem a13723 : GoodAt (mkPar 10 4) tab10 [1, 3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0343.g13723 ⟨a13722, trivial⟩

theorem a13724 : GoodAt (mkPar 10 4) tab10 [3, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0343.g13724 ⟨trivial, a13723, trivial, trivial⟩

theorem a13725 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13725 ⟨trivial, trivial, trivial, trivial⟩

theorem a13726 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13727 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13727 ⟨trivial, trivial, trivial, trivial⟩

theorem a13728 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0343.g13728 ⟨trivial, trivial, a13727, trivial⟩

theorem a13729 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13730 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13731 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13732 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13732 ⟨trivial, a13731, trivial⟩

theorem a13733 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0343.g13733 ⟨trivial, a13732, trivial, trivial⟩

theorem a13734 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0343.g13734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13735 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0343.g13735 ⟨a13734, a13733, a13730, a13729, trivial⟩

theorem a13736 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13736 ⟨trivial, a13735, trivial⟩

theorem a13737 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13738 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0343.g13738 ⟨a13737, trivial⟩

theorem a13739 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0343.g13739 ⟨a13738, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13740 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0343.g13740 ⟨a13739, a13736, a13728, a13726, a13725, trivial⟩

theorem a13741 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13742 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13743 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0343.g13743 ⟨trivial, trivial, a13742, trivial⟩

theorem a13744 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13744 ⟨trivial, trivial, trivial, trivial⟩

theorem a13745 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13746 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13746 ⟨trivial, a13745, trivial⟩

theorem a13747 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0343.g13747 ⟨trivial, a13746, trivial, trivial⟩

theorem a13748 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0343.g13748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13749 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0343.g13749 ⟨a13748, a13747, trivial, a13744, trivial⟩

theorem a13750 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13751 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13752 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13753 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13754 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13754 ⟨trivial, a13753, trivial⟩

theorem a13755 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0343.g13755 ⟨trivial, a13754, trivial, a13752, trivial⟩

theorem a13756 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0343.g13756 ⟨trivial, a13755, trivial⟩

theorem a13757 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0343.g13757 ⟨trivial, a13756, a13751, trivial⟩

theorem a13758 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0343.g13758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13759 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0343.g13759 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
