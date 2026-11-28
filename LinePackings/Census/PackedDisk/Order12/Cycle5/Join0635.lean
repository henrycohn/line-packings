module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2540
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2541
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2542
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2543
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0634

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101600 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2540.g101600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101601 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101601 ⟨trivial, a101600, trivial⟩

theorem a101602 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2540.g101602 ⟨trivial, a101601, trivial, trivial, trivial, trivial⟩

theorem a101603 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101603 ⟨trivial, a101602, trivial⟩

theorem a101604 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101604 ⟨trivial, a101603, trivial⟩

theorem a101605 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2540.g101605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101606 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2540.g101606 ⟨a101605, a101604, a101599, trivial, trivial, trivial, a101598, trivial⟩

theorem a101607 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2540.g101607 ⟨a101606, trivial, trivial⟩

theorem a101608 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101608 ⟨trivial, a101607, trivial⟩

theorem a101609 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2540.g101609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2540.g101610 ⟨trivial, trivial, trivial⟩

theorem a101611 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101611 ⟨trivial, a101610, trivial⟩

theorem a101612 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2540.g101612 ⟨trivial, a101611, trivial, trivial⟩

theorem a101613 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101613 ⟨trivial, a101612, trivial⟩

theorem a101614 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 43 Block2540.g101614 ⟨trivial, a101613, trivial, a101609, trivial, trivial, trivial⟩

theorem a101615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2540.g101615 ⟨a101614, a101608, a101597, trivial, trivial⟩

theorem a101616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2540.g101616 ⟨a101615, a101596, trivial⟩

theorem a101617 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2540.g101617 ⟨trivial, trivial, trivial, trivial⟩

theorem a101618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101618 ⟨trivial, a101617, trivial⟩

theorem a101619 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2540.g101619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101620 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101620 ⟨trivial, a101619, trivial⟩

theorem a101621 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101621 ⟨trivial, a101620, trivial⟩

theorem a101622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101622 ⟨trivial, a101621, trivial⟩

theorem a101623 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2540.g101623 ⟨trivial, trivial, trivial, trivial⟩

theorem a101624 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101624 ⟨trivial, a101623, trivial⟩

theorem a101625 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101625 ⟨trivial, a101624, trivial⟩

theorem a101626 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2540.g101626 ⟨trivial, trivial, a101625, trivial, trivial, trivial, trivial, trivial⟩

theorem a101627 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2540.g101627 ⟨a101626, a101622, trivial, trivial, a101618, trivial⟩

theorem a101628 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2540.g101628 ⟨a101627, trivial, trivial⟩

theorem a101629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2540.g101629 ⟨trivial, trivial, trivial, trivial⟩

theorem a101630 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2540.g101630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101631 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2540.g101631 ⟨a101630, trivial, trivial, trivial, a101629, trivial⟩

theorem a101632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2540.g101632 ⟨a101631, a101628, trivial⟩

theorem a101633 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2540.g101633 ⟨trivial, trivial, trivial⟩

theorem a101634 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101634 ⟨trivial, a101633, trivial⟩

theorem a101635 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2540.g101635 ⟨a101634, trivial⟩

theorem a101636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2540.g101636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101637 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2540.g101637 ⟨a101636, trivial, trivial⟩

theorem a101638 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2540.g101638 ⟨trivial, a101637, trivial⟩

theorem a101639 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2540.g101639 ⟨trivial, trivial, trivial⟩

theorem a101640 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101640 ⟨trivial, a101639, trivial⟩

theorem a101641 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2541.g101641 ⟨trivial, a101640, a101638, trivial⟩

theorem a101642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2541.g101642 ⟨a101641, a101635, a101632, trivial⟩

theorem a101643 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2541.g101643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2541.g101644 ⟨a101643, trivial, trivial, trivial, trivial⟩

theorem a101645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2541.g101645 ⟨trivial, trivial, a101644, trivial⟩

theorem a101646 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101646 ⟨trivial, trivial, trivial, trivial⟩

theorem a101647 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2541.g101647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2541.g101648 ⟨a101647, a101646, trivial⟩

theorem a101649 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2541.g101649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101650 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2541.g101650 ⟨trivial, trivial, a101649, trivial⟩

theorem a101651 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2541.g101651 ⟨trivial, trivial, a101650, trivial⟩

theorem a101652 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2541.g101652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101653 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2541.g101653 ⟨a101652, trivial, trivial, trivial, trivial, trivial, a101651, trivial⟩

theorem a101654 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2541.g101654 ⟨a101653, a101648, a101645, trivial, trivial⟩

theorem a101655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101655 ⟨trivial, trivial, trivial, trivial⟩

theorem a101656 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101656 ⟨trivial, trivial, trivial, trivial⟩

theorem a101657 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101657 ⟨trivial, a101656, trivial⟩

theorem a101658 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2541.g101658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2541.g101659 ⟨a101658, a101657, trivial, a101655, trivial, trivial⟩

theorem a101660 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101660 ⟨trivial, trivial, trivial, trivial⟩

theorem a101661 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2541.g101661 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101662 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101662 ⟨trivial, a101661, trivial⟩

theorem a101663 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2541.g101663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101664 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2541.g101664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101663, trivial⟩

theorem a101665 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2541.g101665 ⟨a101664, a101662, a101660, trivial, trivial, trivial, a101659, trivial⟩

theorem a101666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2541.g101666 ⟨a101665, a101654, trivial⟩

theorem a101667 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2541.g101667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101668 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2541.g101668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2541.g101669 ⟨a101668, trivial, trivial, trivial, trivial⟩

theorem a101670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101670 ⟨trivial, a101669, trivial⟩

theorem a101671 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2541.g101671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101672 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2541.g101672 ⟨a101671, a101670, a101667, trivial⟩

theorem a101673 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101673 ⟨trivial, trivial, trivial, trivial⟩

theorem a101674 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2541.g101674 ⟨trivial, trivial, a101673, trivial⟩

theorem a101675 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2541.g101675 ⟨a101674, trivial, a101672, trivial⟩

theorem a101676 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2541.g101676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101677 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101677 ⟨trivial, a101676, trivial⟩

theorem a101678 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2541.g101678 ⟨trivial, a101677, trivial⟩

theorem a101679 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2541.g101679 ⟨trivial, trivial, trivial, trivial⟩

theorem a101680 : GoodAt (mkPar 12 5) tab12 [2, 2, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2542.g101680 ⟨trivial, trivial, trivial⟩

theorem a101681 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2542.g101681 ⟨trivial, a101680, a101679, trivial, trivial⟩

theorem a101682 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2542.g101682 ⟨a101681, a101678, a101675, trivial⟩

theorem a101683 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2542.g101683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101684 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2542.g101684 ⟨a101683, trivial, trivial, trivial⟩

theorem a101685 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2542.g101685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101686 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2542.g101686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a101685, trivial⟩

theorem a101687 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2542.g101687 ⟨a101686, a101684, trivial⟩

theorem a101688 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2542.g101688 ⟨trivial, trivial, trivial, trivial⟩

theorem a101689 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2542.g101689 ⟨trivial, trivial, trivial, trivial⟩

theorem a101690 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2542.g101690 ⟨trivial, trivial, trivial, trivial⟩

theorem a101691 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2542.g101691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101692 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2542.g101692 ⟨trivial, trivial, trivial, trivial, trivial, a101691, trivial⟩

theorem a101693 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2542.g101693 ⟨a101692, a101690, a101689, trivial⟩

theorem a101694 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101694 ⟨trivial, a101693, trivial⟩

theorem a101695 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2542.g101695 ⟨trivial, trivial, trivial, trivial⟩

theorem a101696 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2542.g101696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101697 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101697 ⟨trivial, a101696, trivial⟩

theorem a101698 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2542.g101698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101699 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2542.g101699 ⟨a101698, a101697, trivial, trivial, trivial, trivial, trivial, a101695, trivial⟩

theorem a101700 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2542.g101700 ⟨a101699, a101694, a101688, trivial, trivial, trivial⟩

theorem a101701 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2542.g101701 ⟨trivial, trivial, trivial, trivial⟩

theorem a101702 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101702 ⟨trivial, a101701, trivial⟩

theorem a101703 : GoodAt (mkPar 12 5) tab12 [5, 0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2542.g101703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2542.g101704 ⟨a101703, a101702, trivial, trivial, trivial, trivial, trivial⟩

theorem a101705 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2542.g101705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101706 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101706 ⟨trivial, a101705, trivial⟩

theorem a101707 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2542.g101707 ⟨trivial, a101706, trivial, trivial, trivial, trivial, trivial⟩

theorem a101708 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101708 ⟨trivial, a101707, trivial⟩

theorem a101709 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2542.g101709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101710 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2542.g101710 ⟨a101709, a101708, trivial, trivial, trivial, trivial, a101704, trivial⟩

theorem a101711 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2542.g101711 ⟨a101710, a101700, trivial⟩

theorem a101712 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2542.g101712 ⟨trivial, trivial, trivial⟩

theorem a101713 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101713 ⟨trivial, a101712, trivial⟩

theorem a101714 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2542.g101714 ⟨a101713, a101711, trivial⟩

theorem a101715 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2542.g101715 ⟨trivial, trivial, trivial⟩

theorem a101716 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2542.g101716 ⟨trivial, trivial, trivial⟩

theorem a101717 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2542.g101717 ⟨trivial, a101716, trivial⟩

theorem a101718 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2542.g101718 ⟨trivial, a101717, a101715, trivial⟩

theorem a101719 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2542.g101719 ⟨a101718, a101714, a101687, trivial⟩

theorem a101720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101720 ⟨trivial, trivial, trivial, trivial⟩

theorem a101721 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101721 ⟨trivial, trivial, trivial, trivial⟩

theorem a101722 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2543.g101722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101723 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2543.g101723 ⟨a101722, a101721, a101720, trivial, trivial⟩

theorem a101724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2543.g101724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101725 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101725 ⟨trivial, a101724, trivial⟩

theorem a101726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2543.g101726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101727 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2543.g101727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a101726, trivial⟩

theorem a101728 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2543.g101728 ⟨a101727, a101725, a101723, trivial⟩

theorem a101729 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101729 ⟨trivial, trivial, trivial, trivial⟩

theorem a101730 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2543.g101730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101731 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2543.g101731 ⟨trivial, trivial, a101730, trivial⟩

theorem a101732 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101732 ⟨trivial, trivial, trivial, trivial⟩

theorem a101733 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101733 ⟨trivial, a101732, trivial⟩

theorem a101734 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2543.g101734 ⟨trivial, a101733, a101731, trivial⟩

theorem a101735 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101735 ⟨trivial, trivial, trivial, trivial⟩

theorem a101736 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101736 ⟨trivial, trivial, trivial, trivial⟩

theorem a101737 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101737 ⟨trivial, a101736, trivial⟩

theorem a101738 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2543.g101738 ⟨trivial, a101737, trivial, trivial, trivial, trivial, trivial⟩

theorem a101739 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2543.g101739 ⟨trivial, trivial, trivial⟩

theorem a101740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2543.g101740 ⟨trivial, a101739, trivial, trivial, trivial, trivial, trivial⟩

theorem a101741 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101741 ⟨trivial, a101740, trivial⟩

theorem a101742 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2543.g101742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101743 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2543.g101743 ⟨a101742, a101741, a101738, trivial⟩

theorem a101744 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101744 ⟨trivial, a101743, trivial⟩

theorem a101745 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2543.g101745 ⟨trivial, a101744, a101735, trivial⟩

theorem a101746 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101746 ⟨trivial, trivial, trivial, trivial⟩

theorem a101747 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101747 ⟨trivial, a101746, trivial⟩

theorem a101748 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2543.g101748 ⟨trivial, a101747, trivial, trivial, trivial, trivial⟩

theorem a101749 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101749 ⟨trivial, a101748, trivial⟩

theorem a101750 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2543.g101750 ⟨trivial, a101749, trivial⟩

theorem a101751 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101751 ⟨trivial, trivial, trivial, trivial⟩

theorem a101752 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2543.g101752 ⟨trivial, trivial, trivial, trivial⟩

theorem a101753 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2543.g101753 ⟨a101752, trivial⟩

theorem a101754 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2543.g101754 ⟨a101753, trivial, trivial⟩

theorem a101755 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2543.g101755 ⟨trivial, trivial, trivial⟩

theorem a101756 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2543.g101756 ⟨a101755, trivial⟩

theorem a101757 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2543.g101757 ⟨a101756, a101754, trivial, trivial, trivial, trivial, a101751, trivial⟩

theorem a101758 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2543.g101758 ⟨a101757, a101750, a101745, a101734, a101729, trivial, trivial, a101728, trivial⟩

theorem a101759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2543.g101759 ⟨a101758, a101719, a101682, trivial, trivial, a101666, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
