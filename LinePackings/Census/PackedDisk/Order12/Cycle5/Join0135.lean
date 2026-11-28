module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0540
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0541
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0542
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0543
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0115
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0122
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0125
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0126
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0131
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0132
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0133
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0134

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a21600 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0540.g21600 ⟨trivial, trivial, trivial⟩

theorem a21601 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21601 ⟨trivial, a21600, trivial⟩

theorem a21602 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21602 ⟨trivial, a21601, trivial⟩

theorem a21603 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0540.g21603 ⟨trivial, a21602, trivial, trivial, trivial⟩

theorem a21604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0540.g21604 ⟨trivial, trivial, trivial⟩

theorem a21605 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21605 ⟨trivial, a21604, trivial⟩

theorem a21606 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0540.g21606 ⟨trivial, a21605, trivial, trivial, trivial⟩

theorem a21607 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21607 ⟨trivial, a21606, trivial⟩

theorem a21608 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0540.g21608 ⟨trivial, a21607, trivial, trivial, a21603, trivial⟩

theorem a21609 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21609 ⟨trivial, a21608, trivial⟩

theorem a21610 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0540.g21610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21611 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0540.g21611 ⟨a21610, a21609, a21599, a21598, trivial, trivial, trivial, a21597, trivial⟩

theorem a21612 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0540.g21612 ⟨a21611, a21591, a21547, trivial, a21545, trivial⟩

theorem a21613 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0540.g21613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21614 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21614 ⟨trivial, a21613, trivial⟩

theorem a21615 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0540.g21615 ⟨trivial, a21614, trivial, trivial, trivial, trivial⟩

theorem a21616 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21616 ⟨trivial, a21615, trivial⟩

theorem a21617 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0540.g21617 ⟨a21616, a21612, trivial⟩

theorem a21618 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0540.g21618 ⟨trivial, trivial, trivial⟩

theorem a21619 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21619 ⟨trivial, a21618, trivial⟩

theorem a21620 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0540.g21620 ⟨trivial, a21619, trivial, trivial⟩

theorem a21621 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0540.g21621 ⟨trivial, a21620, trivial, trivial⟩

theorem a21622 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21622 ⟨trivial, a21621, trivial⟩

theorem a21623 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0540.g21623 ⟨trivial, a21622, trivial, trivial, trivial, trivial⟩

theorem a21624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0540.g21624 ⟨trivial, trivial, trivial, trivial⟩

theorem a21625 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0540.g21625 ⟨trivial, a21624, trivial, trivial⟩

theorem a21626 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0540.g21626 ⟨trivial, trivial, trivial, trivial, a21625, trivial⟩

theorem a21627 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21627 ⟨trivial, a21626, trivial⟩

theorem a21628 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0540.g21628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21629 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0540.g21629 ⟨a21628, a21627, trivial, trivial, trivial, a21623, trivial⟩

theorem a21630 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0540.g21630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21631 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0540.g21631 ⟨a21630, trivial⟩

theorem a21632 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0540.g21632 ⟨trivial, trivial, a21631, trivial⟩

theorem a21633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0540.g21633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21634 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21634 ⟨trivial, a21633, trivial⟩

theorem a21635 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0540.g21635 ⟨trivial, a21634, trivial, trivial, trivial⟩

theorem a21636 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0540.g21636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21637 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0540.g21637 ⟨trivial, a21636, trivial⟩

theorem a21638 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0540.g21638 ⟨trivial, a21637, trivial, trivial, a21635, trivial⟩

theorem a21639 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0540.g21639 ⟨trivial, trivial, a21638, trivial⟩

theorem a21640 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0541.g21640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21641 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0541.g21641 ⟨trivial, trivial, trivial⟩

theorem a21642 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21642 ⟨trivial, a21641, trivial⟩

theorem a21643 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21643 ⟨trivial, a21642, trivial⟩

theorem a21644 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0541.g21644 ⟨trivial, a21643, trivial, trivial⟩

theorem a21645 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0541.g21645 ⟨trivial, a21644, trivial, trivial, trivial⟩

theorem a21646 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21646 ⟨trivial, a21645, trivial⟩

theorem a21647 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0541.g21647 ⟨trivial, a21646, trivial, trivial, a21640, trivial⟩

theorem a21648 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0541.g21648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21649 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0541.g21649 ⟨trivial, trivial, a21648, trivial⟩

theorem a21650 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0541.g21650 ⟨trivial, trivial, trivial⟩

theorem a21651 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21651 ⟨trivial, a21650, trivial⟩

theorem a21652 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0541.g21652 ⟨trivial, a21651, trivial, trivial⟩

theorem a21653 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0541.g21653 ⟨trivial, a21652, trivial, trivial, trivial⟩

theorem a21654 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0541.g21654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21655 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21655 ⟨trivial, a21654, trivial⟩

theorem a21656 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0541.g21656 ⟨trivial, a21655, trivial, trivial⟩

theorem a21657 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0541.g21657 ⟨trivial, trivial, trivial, trivial⟩

theorem a21658 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0541.g21658 ⟨trivial, a21657, trivial, trivial, trivial⟩

theorem a21659 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21659 ⟨trivial, a21658, trivial⟩

theorem a21660 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 18 Block0541.g21660 ⟨trivial, a21659, a21656, trivial, a21653, trivial⟩

theorem a21661 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21661 ⟨trivial, a21660, trivial⟩

theorem a21662 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0541.g21662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21663 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0541.g21663 ⟨a21662, a21661, a21649, trivial, trivial, a21647, trivial⟩

theorem a21664 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0541.g21664 ⟨trivial, a21663, trivial⟩

theorem a21665 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0541.g21665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21666 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0541.g21666 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21667 : GoodAt (mkPar 12 5) tab12 [6, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0541.g21667 ⟨a21666, trivial⟩

theorem a21668 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0541.g21668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21669 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0541.g21669 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21670 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0541.g21670 ⟨a21669, trivial⟩

theorem a21671 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0541.g21671 ⟨a21670, trivial, trivial, trivial, trivial, a21668, trivial⟩

theorem a21672 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0541.g21672 ⟨a21671, trivial⟩

theorem a21673 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0541.g21673 ⟨a21672, a21667, trivial, trivial, trivial, trivial, trivial, a21665, trivial⟩

theorem a21674 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0541.g21674 ⟨a21673, a21664, a21639, a21632, trivial, trivial, trivial, trivial, a21629, trivial⟩

theorem a21675 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 14 Block0541.g21675 ⟨a21674, a21617, a21507, a21485, a21482, trivial, trivial, trivial, a21467, trivial⟩

theorem a21676 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0541.g21676 ⟨a21675, a21439, a21213, a21176, a21169, trivial, trivial, a21166, trivial⟩

theorem a21677 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0541.g21677 ⟨a21676, a21000, a20241, trivial, trivial, a20154, trivial⟩

theorem a21678 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0541.g21678 ⟨a21677, a19613, a18404, trivial⟩

theorem a21679 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0541.g21679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21680 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0542.g21680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0542.g21681 ⟨a21680, a21679, trivial⟩

theorem a21682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21682 ⟨trivial, a21681, trivial⟩

theorem a21683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0542.g21683 ⟨trivial, trivial, trivial⟩

theorem a21684 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0542.g21684 ⟨trivial, trivial, trivial, trivial⟩

theorem a21685 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21685 ⟨trivial, a21684, trivial⟩

theorem a21686 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0542.g21686 ⟨trivial, a21685, trivial, trivial, trivial, trivial, a21683, trivial⟩

theorem a21687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0542.g21687 ⟨a21686, a21682, trivial, trivial⟩

theorem a21688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0542.g21688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21689 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0542.g21689 ⟨trivial, trivial, trivial, trivial, a21688, trivial⟩

theorem a21690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0542.g21690 ⟨a21689, a21687, trivial⟩

theorem a21691 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0542.g21691 ⟨trivial, trivial, trivial, trivial⟩

theorem a21692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0542.g21692 ⟨trivial, trivial, trivial⟩

theorem a21693 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21693 ⟨trivial, a21692, trivial⟩

theorem a21694 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0542.g21694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21695 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0542.g21695 ⟨a21694, a21693, trivial, trivial⟩

theorem a21696 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0542.g21696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21697 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0542.g21697 ⟨a21696, a21695, trivial⟩

theorem a21698 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21698 ⟨trivial, a21697, trivial⟩

theorem a21699 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0542.g21699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21700 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0542.g21700 ⟨trivial, trivial, a21699, trivial⟩

theorem a21701 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0542.g21701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21702 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0542.g21702 ⟨trivial, trivial, a21701, trivial⟩

theorem a21703 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21703 ⟨trivial, a21702, trivial⟩

theorem a21704 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0542.g21704 ⟨trivial, a21703, trivial, trivial, trivial, trivial, trivial, a21700, trivial⟩

theorem a21705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0542.g21705 ⟨a21704, a21698, a21691, trivial, trivial, a21690, trivial⟩

theorem a21706 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0542.g21706 ⟨a21705, trivial, trivial⟩

theorem a21707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0542.g21707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21708 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0542.g21708 ⟨a21707, trivial, trivial⟩

theorem a21709 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0542.g21709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0542.g21710 ⟨a21709, a21708, trivial⟩

theorem a21711 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21711 ⟨trivial, a21710, trivial⟩

theorem a21712 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0542.g21712 ⟨trivial, trivial, trivial, trivial⟩

theorem a21713 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21713 ⟨trivial, a21712, trivial⟩

theorem a21714 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0542.g21714 ⟨trivial, a21713, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21715 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0542.g21715 ⟨a21714, a21711, trivial, trivial⟩

theorem a21716 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0542.g21716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21717 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0542.g21717 ⟨a21716, trivial, trivial⟩

theorem a21718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21718 ⟨trivial, a21717, trivial⟩

theorem a21719 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0542.g21719 ⟨trivial, a21718, trivial⟩

theorem a21720 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0543.g21720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21721 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0543.g21721 ⟨a21720, a21719, trivial, trivial⟩

theorem a21722 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21722 ⟨trivial, a21721, trivial⟩

theorem a21723 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0543.g21723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21724 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0543.g21724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21725 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21725 ⟨trivial, a21724, trivial⟩

theorem a21726 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0543.g21726 ⟨trivial, a21725, trivial, trivial, trivial, trivial, trivial, a21723, trivial⟩

theorem a21727 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0543.g21727 ⟨a21726, a21722, trivial, trivial, trivial, a21715, trivial⟩

theorem a21728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0543.g21728 ⟨a21727, trivial, a21706, trivial⟩

theorem a21729 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0543.g21729 ⟨trivial, trivial, trivial, trivial⟩

theorem a21730 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0543.g21730 ⟨a21729, trivial, trivial⟩

theorem a21731 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0543.g21731 ⟨trivial, trivial, trivial, trivial⟩

theorem a21732 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0543.g21732 ⟨a21731, a21730, trivial⟩

theorem a21733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0543.g21733 ⟨trivial, trivial, trivial⟩

theorem a21734 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0543.g21734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21735 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0543.g21735 ⟨a21734, trivial, trivial, trivial, a21733, trivial⟩

theorem a21736 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0543.g21736 ⟨a21735, trivial, trivial, trivial⟩

theorem a21737 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0543.g21737 ⟨trivial, trivial, trivial⟩

theorem a21738 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21738 ⟨trivial, a21737, trivial⟩

theorem a21739 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0543.g21739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0543.g21740 ⟨a21739, a21738, trivial, trivial, trivial⟩

theorem a21741 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0543.g21741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21742 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21742 ⟨trivial, a21741, trivial⟩

theorem a21743 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0543.g21743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21744 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0543.g21744 ⟨a21743, a21742, trivial, trivial, a21740, trivial⟩

theorem a21745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0543.g21745 ⟨a21744, a21736, trivial⟩

theorem a21746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21746 ⟨trivial, a21745, trivial⟩

theorem a21747 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0543.g21747 ⟨trivial, trivial, trivial⟩

theorem a21748 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21748 ⟨trivial, a21747, trivial⟩

theorem a21749 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0543.g21749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0543.g21750 ⟨a21749, a21748, trivial, trivial, trivial⟩

theorem a21751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0543.g21751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21752 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0543.g21752 ⟨trivial, trivial, trivial, trivial, trivial, a21751, trivial⟩

theorem a21753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0543.g21753 ⟨a21752, a21750, trivial⟩

theorem a21754 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0543.g21754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21755 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0543.g21755 ⟨a21754, trivial, trivial, trivial, trivial⟩

theorem a21756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0543.g21756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21757 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0543.g21757 ⟨trivial, a21756, trivial⟩

theorem a21758 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0543.g21758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21759 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0543.g21759 ⟨a21758, a21757, a21755, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
