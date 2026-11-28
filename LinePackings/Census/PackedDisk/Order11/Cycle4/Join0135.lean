module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0540
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0541
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0542
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0543
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0134

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a21600 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0540.g21600 ⟨a21599, trivial, a21598, trivial⟩

theorem a21601 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21601 ⟨trivial, a21600, trivial⟩

theorem a21602 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21602 ⟨trivial, trivial, trivial, trivial⟩

theorem a21603 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21604 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21604 ⟨trivial, a21603, trivial⟩

theorem a21605 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0540.g21605 ⟨trivial, a21604, trivial, trivial, trivial, trivial, a21602, trivial⟩

theorem a21606 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0540.g21606 ⟨a21605, a21601, a21597, trivial⟩

theorem a21607 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21607 ⟨trivial, a21606, trivial⟩

theorem a21608 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21608 ⟨trivial, trivial, trivial, trivial⟩

theorem a21609 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21609 ⟨trivial, trivial, trivial, trivial⟩

theorem a21610 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0540.g21610 ⟨trivial, trivial, trivial, trivial⟩

theorem a21611 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21611 ⟨trivial, a21610, trivial⟩

theorem a21612 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0540.g21612 ⟨trivial, a21611, trivial, a21609, trivial⟩

theorem a21613 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21613 ⟨trivial, a21612, trivial⟩

theorem a21614 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0540.g21614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21615 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0540.g21615 ⟨a21614, a21613, trivial, trivial, trivial, trivial, a21608, trivial⟩

theorem a21616 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0540.g21616 ⟨a21615, a21607, a21594, trivial, trivial⟩

theorem a21617 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0540.g21617 ⟨a21616, a21593, trivial⟩

theorem a21618 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0540.g21618 ⟨trivial, trivial, trivial⟩

theorem a21619 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21619 ⟨trivial, a21618, trivial⟩

theorem a21620 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21620 ⟨trivial, a21619, trivial⟩

theorem a21621 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0540.g21621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21622 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0540.g21622 ⟨a21621, a21620, trivial, trivial, trivial⟩

theorem a21623 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0540.g21623 ⟨a21622, trivial, trivial⟩

theorem a21624 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21625 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21625 ⟨trivial, a21624, trivial⟩

theorem a21626 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21626 ⟨trivial, a21625, trivial⟩

theorem a21627 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0540.g21627 ⟨trivial, trivial, trivial⟩

theorem a21628 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0540.g21628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21629 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0540.g21629 ⟨a21628, trivial, a21627, trivial⟩

theorem a21630 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21630 ⟨trivial, a21629, trivial⟩

theorem a21631 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21632 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0540.g21632 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21633 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21633 ⟨trivial, a21632, trivial⟩

theorem a21634 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21634 ⟨trivial, a21633, trivial⟩

theorem a21635 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0540.g21635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21636 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0540.g21636 ⟨trivial, a21635, trivial⟩

theorem a21637 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0540.g21637 ⟨trivial, a21636, a21634, trivial, trivial, trivial, a21631, trivial⟩

theorem a21638 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0540.g21638 ⟨a21637, a21630, a21626, trivial, trivial, trivial⟩

theorem a21639 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0540.g21639 ⟨a21638, a21623, trivial⟩

theorem a21640 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21640 ⟨trivial, trivial, trivial, trivial⟩

theorem a21641 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21642 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21642 ⟨trivial, a21641, trivial⟩

theorem a21643 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0541.g21643 ⟨trivial, a21642, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21644 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21644 ⟨a21643, a21640, trivial⟩

theorem a21645 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21646 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0541.g21646 ⟨a21645, trivial, trivial⟩

theorem a21647 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21647 ⟨trivial, a21646, trivial⟩

theorem a21648 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21648 ⟨trivial, a21647, trivial⟩

theorem a21649 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21650 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0541.g21650 ⟨a21649, trivial, trivial, trivial⟩

theorem a21651 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21651 ⟨trivial, trivial, trivial, trivial⟩

theorem a21652 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21652 ⟨trivial, a21651, trivial⟩

theorem a21653 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21654 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21654 ⟨trivial, a21653, trivial⟩

theorem a21655 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0541.g21655 ⟨trivial, a21654, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21656 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0541.g21656 ⟨a21655, a21652, a21650, trivial⟩

theorem a21657 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21657 ⟨trivial, a21656, trivial⟩

theorem a21658 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21658 ⟨trivial, trivial, trivial, trivial⟩

theorem a21659 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21660 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21660 ⟨trivial, a21659, trivial⟩

theorem a21661 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21661 ⟨trivial, a21660, trivial⟩

theorem a21662 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0541.g21662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21663 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21663 ⟨trivial, a21662, trivial⟩

theorem a21664 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 158 Block0541.g21664 ⟨trivial, a21663, a21661, trivial, trivial, trivial, trivial, a21658, trivial⟩

theorem a21665 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0541.g21665 ⟨a21664, a21657, a21648, trivial, a21644, trivial⟩

theorem a21666 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21666 ⟨a21665, a21639, trivial⟩

theorem a21667 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0541.g21667 ⟨trivial, trivial, trivial⟩

theorem a21668 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21668 ⟨trivial, a21667, trivial⟩

theorem a21669 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21669 ⟨a21668, a21666, trivial⟩

theorem a21670 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0541.g21670 ⟨trivial, trivial, trivial⟩

theorem a21671 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0541.g21671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21672 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21672 ⟨a21671, a21670, trivial⟩

theorem a21673 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0541.g21673 ⟨trivial, trivial, trivial⟩

theorem a21674 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21674 ⟨trivial, trivial, trivial, trivial⟩

theorem a21675 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0541.g21675 ⟨trivial, a21674, trivial⟩

theorem a21676 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0541.g21676 ⟨trivial, a21675, trivial, trivial, trivial, a21673, trivial⟩

theorem a21677 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0541.g21677 ⟨a21676, a21672, trivial⟩

theorem a21678 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0541.g21678 ⟨trivial, trivial, trivial, trivial⟩

theorem a21679 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0541.g21679 ⟨trivial, trivial, trivial⟩

theorem a21680 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0542.g21680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21681 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0542.g21681 ⟨a21680, a21679, trivial⟩

theorem a21682 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0542.g21682 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21683 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0542.g21683 ⟨a21682, trivial, trivial, trivial⟩

theorem a21684 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0542.g21684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21685 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0542.g21685 ⟨a21684, a21683, trivial⟩

theorem a21686 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21686 ⟨trivial, a21685, trivial⟩

theorem a21687 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0542.g21687 ⟨trivial, trivial, trivial⟩

theorem a21688 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21688 ⟨trivial, trivial, trivial, trivial⟩

theorem a21689 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21689 ⟨trivial, a21688, trivial⟩

theorem a21690 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0542.g21690 ⟨trivial, a21689, trivial, trivial, trivial, a21687, trivial⟩

theorem a21691 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0542.g21691 ⟨a21690, a21686, a21681, trivial⟩

theorem a21692 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21692 ⟨trivial, a21691, trivial⟩

theorem a21693 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0542.g21693 ⟨trivial, trivial, trivial⟩

theorem a21694 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21694 ⟨trivial, a21693, trivial⟩

theorem a21695 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0542.g21695 ⟨trivial, a21694, trivial, trivial⟩

theorem a21696 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21696 ⟨trivial, trivial, trivial, trivial⟩

theorem a21697 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0542.g21697 ⟨trivial, trivial, a21696, trivial⟩

theorem a21698 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21698 ⟨trivial, a21697, trivial⟩

theorem a21699 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0542.g21699 ⟨trivial, a21698, trivial, trivial, trivial⟩

theorem a21700 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21700 ⟨trivial, a21699, trivial⟩

theorem a21701 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0542.g21701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21702 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0542.g21702 ⟨a21701, a21700, trivial, trivial, trivial, trivial, trivial, a21695, trivial⟩

theorem a21703 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0542.g21703 ⟨a21702, a21692, a21678, trivial, a21677, trivial⟩

theorem a21704 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0542.g21704 ⟨a21703, a21669, a21617, trivial⟩

theorem a21705 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0542.g21705 ⟨trivial, trivial, trivial⟩

theorem a21706 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0542.g21706 ⟨trivial, trivial, trivial⟩

theorem a21707 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21707 ⟨trivial, a21706, trivial⟩

theorem a21708 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0542.g21708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21709 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0542.g21709 ⟨a21708, a21707, a21705, trivial⟩

theorem a21710 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21710 ⟨trivial, a21709, trivial⟩

theorem a21711 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0542.g21711 ⟨a21710, a21704, trivial⟩

theorem a21712 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0542.g21712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21713 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0542.g21713 ⟨a21712, trivial⟩

theorem a21714 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21714 ⟨trivial, trivial, trivial, trivial⟩

theorem a21715 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0542.g21715 ⟨trivial, trivial, trivial, trivial⟩

theorem a21716 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21716 ⟨trivial, a21715, trivial⟩

theorem a21717 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0542.g21717 ⟨trivial, a21716, a21714, trivial⟩

theorem a21718 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0542.g21718 ⟨trivial, a21717, trivial⟩

theorem a21719 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0542.g21719 ⟨trivial, a21718, trivial, trivial, trivial, trivial⟩

theorem a21720 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0543.g21720 ⟨a21719, trivial, a21713, trivial⟩

theorem a21721 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21721 ⟨trivial, trivial, trivial, trivial⟩

theorem a21722 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0543.g21722 ⟨trivial, trivial, trivial⟩

theorem a21723 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21724 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0543.g21724 ⟨a21723, a21722, trivial⟩

theorem a21725 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21726 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0543.g21726 ⟨a21725, a21724, trivial⟩

theorem a21727 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21727 ⟨trivial, trivial, trivial, trivial⟩

theorem a21728 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21728 ⟨trivial, a21727, trivial⟩

theorem a21729 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21729 ⟨trivial, a21728, trivial⟩

theorem a21730 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0543.g21730 ⟨trivial, a21729, trivial, trivial⟩

theorem a21731 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0543.g21731 ⟨trivial, trivial, trivial⟩

theorem a21732 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21732 ⟨trivial, trivial, trivial, trivial⟩

theorem a21733 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21733 ⟨trivial, trivial, trivial, trivial⟩

theorem a21734 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21734 ⟨trivial, a21733, trivial⟩

theorem a21735 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0543.g21735 ⟨trivial, a21734, a21732, trivial, trivial, a21731, trivial⟩

theorem a21736 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0543.g21736 ⟨a21735, a21730, a21726, trivial⟩

theorem a21737 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21737 ⟨trivial, a21736, trivial⟩

theorem a21738 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21738 ⟨trivial, trivial, trivial, trivial⟩

theorem a21739 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21739 ⟨trivial, trivial, trivial, trivial⟩

theorem a21740 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21740 ⟨trivial, a21739, trivial⟩

theorem a21741 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21741 ⟨trivial, a21740, trivial⟩

theorem a21742 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0543.g21742 ⟨trivial, a21741, trivial, trivial, trivial⟩

theorem a21743 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21743 ⟨trivial, a21742, trivial⟩

theorem a21744 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0543.g21744 ⟨trivial, a21743, trivial, trivial, trivial, a21738, trivial⟩

theorem a21745 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0543.g21745 ⟨a21744, a21737, a21721, a21720, trivial⟩

theorem a21746 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21746 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21747 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0543.g21747 ⟨a21746, trivial, trivial, trivial⟩

theorem a21748 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0543.g21748 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21749 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21749 ⟨trivial, a21748, trivial⟩

theorem a21750 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0543.g21750 ⟨trivial, a21749, trivial, trivial, trivial, trivial⟩

theorem a21751 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0543.g21751 ⟨a21750, trivial, a21747, trivial⟩

theorem a21752 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0543.g21752 ⟨trivial, trivial, trivial, trivial⟩

theorem a21753 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0543.g21753 ⟨trivial, trivial, trivial⟩

theorem a21754 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0543.g21754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21755 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0543.g21755 ⟨a21754, a21753, trivial, trivial, trivial⟩

theorem a21756 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0543.g21756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21757 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0543.g21757 ⟨a21756, trivial, trivial, trivial, trivial⟩

theorem a21758 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0543.g21758 ⟨trivial, a21757, trivial⟩

theorem a21759 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0543.g21759 ⟨trivial, a21758, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
