module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0540
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0541
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0542
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0543
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0134

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a21600 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21600 ⟨trivial, trivial, trivial, trivial⟩

theorem a21601 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0540.g21601 ⟨trivial, trivial, a21600, trivial⟩

theorem a21602 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21602 ⟨trivial, a21601, trivial⟩

theorem a21603 : GoodAt (mkPar 10 4) tab10 [8, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0540.g21603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21604 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 70 Block0540.g21604 ⟨a21603, a21602, trivial, a21599, a21598, a21597, trivial, trivial, a21596, trivial⟩

theorem a21605 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0540.g21605 ⟨a21604, a21594, trivial, trivial⟩

theorem a21606 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21606 ⟨trivial, trivial, trivial, trivial⟩

theorem a21607 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0540.g21607 ⟨trivial, trivial, trivial⟩

theorem a21608 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21608 ⟨trivial, a21607, trivial⟩

theorem a21609 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0540.g21609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21610 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0540.g21610 ⟨a21609, a21608, trivial, trivial⟩

theorem a21611 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21611 ⟨trivial, a21610, trivial⟩

theorem a21612 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0540.g21612 ⟨trivial, a21611, trivial, a21606, trivial⟩

theorem a21613 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21613 ⟨trivial, trivial, trivial, trivial⟩

theorem a21614 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0540.g21614 ⟨trivial, trivial, trivial⟩

theorem a21615 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0540.g21615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21616 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0540.g21616 ⟨trivial, trivial, a21615, trivial⟩

theorem a21617 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0540.g21617 ⟨trivial, trivial, trivial, trivial, trivial, a21616, trivial⟩

theorem a21618 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0540.g21618 ⟨a21617, a21614, a21613, trivial⟩

theorem a21619 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21620 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0540.g21620 ⟨trivial, trivial, trivial, trivial, trivial, a21619, trivial⟩

theorem a21621 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0540.g21621 ⟨a21620, a21618, trivial⟩

theorem a21622 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21622 ⟨trivial, a21621, trivial⟩

theorem a21623 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21623 ⟨trivial, trivial, trivial, trivial⟩

theorem a21624 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0540.g21624 ⟨trivial, trivial, a21623, trivial⟩

theorem a21625 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21626 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21627 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0540.g21627 ⟨trivial, trivial, a21626, trivial⟩

theorem a21628 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21628 ⟨trivial, a21627, trivial⟩

theorem a21629 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0540.g21629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21630 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0540.g21630 ⟨a21629, a21628, trivial, a21625, trivial, trivial, trivial, a21624, trivial⟩

theorem a21631 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0540.g21631 ⟨a21630, a21622, trivial, trivial⟩

theorem a21632 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21632 ⟨trivial, a21631, trivial⟩

theorem a21633 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21633 ⟨trivial, trivial, trivial, trivial⟩

theorem a21634 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0540.g21634 ⟨trivial, trivial, a21633, trivial⟩

theorem a21635 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21635 ⟨trivial, a21634, trivial⟩

theorem a21636 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0540.g21636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21637 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0540.g21637 ⟨a21636, a21635, trivial, trivial, trivial⟩

theorem a21638 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21639 : GoodAt (mkPar 10 4) tab10 [3, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0540.g21639 ⟨trivial, trivial, trivial, a21638, trivial⟩

theorem a21640 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21641 : GoodAt (mkPar 10 4) tab10 [2, 4, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21641 ⟨trivial, a21640, trivial⟩

theorem a21642 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0541.g21642 ⟨trivial, a21641, trivial, trivial, trivial⟩

theorem a21643 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21643 ⟨trivial, trivial, trivial, trivial⟩

theorem a21644 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21645 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0541.g21645 ⟨a21644, trivial, a21643, trivial⟩

theorem a21646 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21646 ⟨trivial, a21645, trivial⟩

theorem a21647 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0541.g21647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21648 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0541.g21648 ⟨a21647, a21646, trivial, trivial, trivial⟩

theorem a21649 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21649 ⟨trivial, a21648, trivial⟩

theorem a21650 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0541.g21650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21651 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0541.g21651 ⟨a21650, a21649, trivial, a21642, a21639, trivial, trivial, a21637, trivial⟩

theorem a21652 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0541.g21652 ⟨a21651, a21632, trivial, a21612, trivial, trivial, a21605, trivial⟩

theorem a21653 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0541.g21653 ⟨a21652, a21583, a21537, trivial⟩

theorem a21654 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21655 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0541.g21655 ⟨a21654, trivial, trivial⟩

theorem a21656 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21656 ⟨trivial, trivial, trivial, trivial⟩

theorem a21657 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21658 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0541.g21658 ⟨a21657, trivial, trivial, trivial, a21656, trivial⟩

theorem a21659 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21659 ⟨a21658, a21655, trivial⟩

theorem a21660 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21660 ⟨trivial, a21659, trivial⟩

theorem a21661 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21662 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0541.g21662 ⟨a21661, trivial, trivial⟩

theorem a21663 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21663 ⟨trivial, trivial, trivial, trivial⟩

theorem a21664 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21664 ⟨trivial, a21663, trivial⟩

theorem a21665 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0541.g21665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21666 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0541.g21666 ⟨a21665, a21664, trivial, trivial, a21662, trivial⟩

theorem a21667 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0541.g21667 ⟨a21666, a21660, trivial, trivial⟩

theorem a21668 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0541.g21668 ⟨trivial, trivial, trivial⟩

theorem a21669 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21669 ⟨trivial, a21668, trivial⟩

theorem a21670 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0541.g21670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21671 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0541.g21671 ⟨a21670, a21669, trivial, trivial, trivial⟩

theorem a21672 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21672 ⟨trivial, trivial, trivial, trivial⟩

theorem a21673 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21673 ⟨trivial, a21672, trivial⟩

theorem a21674 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0541.g21674 ⟨trivial, a21673, trivial, trivial, trivial⟩

theorem a21675 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21675 ⟨trivial, a21674, trivial⟩

theorem a21676 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21677 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0541.g21677 ⟨a21676, a21675, trivial, trivial, a21671, trivial⟩

theorem a21678 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21678 ⟨a21677, a21667, trivial⟩

theorem a21679 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21679 ⟨trivial, trivial, trivial, trivial⟩

theorem a21680 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21680 ⟨trivial, a21679, trivial⟩

theorem a21681 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21681 ⟨trivial, a21680, trivial⟩

theorem a21682 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0542.g21682 ⟨a21681, trivial⟩

theorem a21683 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21683 ⟨trivial, trivial, trivial, trivial⟩

theorem a21684 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21684 ⟨trivial, a21683, trivial⟩

theorem a21685 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21685 ⟨trivial, trivial, trivial, trivial⟩

theorem a21686 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21686 ⟨trivial, a21685, trivial⟩

theorem a21687 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21687 ⟨trivial, a21686, trivial⟩

theorem a21688 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0542.g21688 ⟨trivial, a21687, a21684, trivial⟩

theorem a21689 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0542.g21689 ⟨a21688, a21682, a21678, trivial⟩

theorem a21690 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21691 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0542.g21691 ⟨a21690, trivial, trivial, trivial⟩

theorem a21692 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21692 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21693 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0542.g21693 ⟨a21692, trivial, a21691, trivial⟩

theorem a21694 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21695 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0542.g21695 ⟨a21694, trivial, trivial⟩

theorem a21696 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0542.g21696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21697 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0542.g21697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21698 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0542.g21698 ⟨a21697, trivial, a21696, trivial⟩

theorem a21699 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0542.g21699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21700 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0542.g21700 ⟨trivial, trivial, trivial, a21699, trivial⟩

theorem a21701 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0542.g21701 ⟨trivial, trivial, trivial, trivial, trivial, a21700, trivial⟩

theorem a21702 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0542.g21702 ⟨a21701, trivial, trivial, trivial, a21698, trivial⟩

theorem a21703 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0542.g21703 ⟨a21702, a21695, a21693, trivial⟩

theorem a21704 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21704 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21705 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0542.g21705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21706 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0542.g21706 ⟨a21705, trivial, a21704, trivial⟩

theorem a21707 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21707 ⟨trivial, trivial, trivial, trivial⟩

theorem a21708 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0542.g21708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21709 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0542.g21709 ⟨trivial, trivial, a21708, trivial⟩

theorem a21710 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21710 ⟨trivial, a21709, trivial⟩

theorem a21711 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0542.g21711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21712 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0542.g21712 ⟨trivial, trivial, trivial, a21711, trivial⟩

theorem a21713 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21714 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21714 ⟨trivial, a21713, trivial⟩

theorem a21715 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0542.g21715 ⟨trivial, a21714, trivial, trivial, trivial, trivial, a21712, trivial⟩

theorem a21716 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0542.g21716 ⟨a21715, a21710, a21707, a21706, trivial⟩

theorem a21717 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0542.g21717 ⟨trivial, trivial, trivial⟩

theorem a21718 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0542.g21718 ⟨trivial, trivial, a21717, trivial⟩

theorem a21719 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21720 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0543.g21720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21721 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0543.g21721 ⟨a21720, trivial, a21719, trivial⟩

theorem a21722 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21722 ⟨trivial, a21721, trivial⟩

theorem a21723 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0543.g21723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21724 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0543.g21724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21725 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21725 ⟨trivial, a21724, trivial⟩

theorem a21726 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0543.g21726 ⟨trivial, a21725, trivial, trivial, a21723, trivial⟩

theorem a21727 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0543.g21727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21728 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21728 ⟨trivial, a21727, trivial⟩

theorem a21729 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21730 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0543.g21730 ⟨trivial, trivial, trivial, trivial, trivial, a21729, trivial⟩

theorem a21731 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0543.g21731 ⟨a21730, a21728, trivial, trivial, trivial, trivial, a21726, trivial⟩

theorem a21732 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0543.g21732 ⟨a21731, a21722, a21718, trivial, trivial, a21716, trivial⟩

theorem a21733 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0543.g21733 ⟨a21732, a21703, trivial⟩

theorem a21734 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0543.g21734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21735 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0543.g21735 ⟨a21734, trivial, trivial⟩

theorem a21736 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21736 ⟨trivial, a21735, trivial⟩

theorem a21737 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0543.g21737 ⟨a21736, a21733, trivial⟩

theorem a21738 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21739 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0543.g21739 ⟨a21738, trivial, trivial, trivial, trivial⟩

theorem a21740 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0543.g21740 ⟨trivial, trivial, a21739, trivial⟩

theorem a21741 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21741 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21742 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0543.g21742 ⟨a21741, trivial, a21740, trivial⟩

theorem a21743 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21743 ⟨trivial, trivial, trivial, trivial⟩

theorem a21744 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0543.g21744 ⟨trivial, trivial, trivial, a21743, trivial⟩

theorem a21745 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0543.g21745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21746 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0543.g21746 ⟨trivial, trivial, a21745, trivial⟩

theorem a21747 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21747 ⟨trivial, a21746, trivial⟩

theorem a21748 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0543.g21748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21749 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0543.g21749 ⟨a21748, a21747, trivial, trivial, trivial, trivial, a21744, trivial⟩

theorem a21750 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0543.g21750 ⟨a21749, a21742, trivial⟩

theorem a21751 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21751 ⟨trivial, trivial, trivial, trivial⟩

theorem a21752 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0543.g21752 ⟨trivial, trivial, a21751, trivial⟩

theorem a21753 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21753 ⟨trivial, trivial, trivial, trivial⟩

theorem a21754 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21754 ⟨trivial, a21753, trivial⟩

theorem a21755 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0543.g21755 ⟨trivial, a21754, a21752, trivial⟩

theorem a21756 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0543.g21756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21757 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0543.g21757 ⟨a21756, trivial, trivial⟩

theorem a21758 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0543.g21758 ⟨trivial, trivial, a21757, trivial⟩

theorem a21759 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21759 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
