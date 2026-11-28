module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1240
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1241
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1242
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1243
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0309

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1240.g49600 ⟨a49599, a49595, trivial⟩

theorem a49601 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49601 ⟨trivial, a49600, trivial⟩

theorem a49602 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1240.g49602 ⟨trivial, trivial, trivial, trivial⟩

theorem a49603 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1240.g49603 ⟨trivial, trivial, trivial⟩

theorem a49604 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1240.g49604 ⟨trivial, a49603, trivial, trivial⟩

theorem a49605 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49605 ⟨trivial, a49604, trivial⟩

theorem a49606 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1240.g49606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49607 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1240.g49607 ⟨a49606, a49605, trivial, trivial, trivial, trivial, a49602, trivial⟩

theorem a49608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1240.g49608 ⟨a49607, a49601, a49594, trivial⟩

theorem a49609 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1240.g49609 ⟨trivial, trivial, trivial⟩

theorem a49610 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1240.g49610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49611 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1240.g49611 ⟨a49610, a49609, trivial⟩

theorem a49612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1240.g49612 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49613 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1240.g49613 ⟨a49612, trivial, trivial⟩

theorem a49614 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1240.g49614 ⟨trivial, trivial, trivial, trivial⟩

theorem a49615 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49615 ⟨trivial, a49614, trivial⟩

theorem a49616 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1240.g49616 ⟨trivial, a49615, trivial, trivial, trivial, trivial⟩

theorem a49617 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1240.g49617 ⟨a49616, a49613, trivial⟩

theorem a49618 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49618 ⟨trivial, a49617, trivial⟩

theorem a49619 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1240.g49619 ⟨trivial, a49618, trivial, a49611, trivial⟩

theorem a49620 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1240.g49620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49621 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1240.g49621 ⟨trivial, trivial, a49620, trivial⟩

theorem a49622 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1240.g49622 ⟨a49621, trivial⟩

theorem a49623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1240.g49623 ⟨trivial, a49622, trivial, trivial, trivial⟩

theorem a49624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1240.g49624 ⟨a49623, trivial, trivial⟩

theorem a49625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1240.g49625 ⟨a49624, trivial⟩

theorem a49626 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1240.g49626 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49627 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1240.g49627 ⟨a49626, trivial, trivial⟩

theorem a49628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1240.g49628 ⟨a49627, a49625, trivial⟩

theorem a49629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1240.g49629 ⟨trivial, trivial, trivial⟩

theorem a49630 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1240.g49630 ⟨trivial, trivial, trivial⟩

theorem a49631 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49631 ⟨trivial, a49630, trivial⟩

theorem a49632 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1240.g49632 ⟨trivial, trivial, trivial, trivial⟩

theorem a49633 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1240.g49633 ⟨trivial, a49632, trivial⟩

theorem a49634 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1240.g49634 ⟨trivial, a49633, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49635 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1240.g49635 ⟨a49634, a49631, trivial, trivial, a49629, trivial⟩

theorem a49636 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1240.g49636 ⟨a49635, a49628, trivial⟩

theorem a49637 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1240.g49637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49638 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1240.g49638 ⟨a49637, trivial, trivial, trivial⟩

theorem a49639 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1240.g49639 ⟨a49638, trivial, trivial⟩

theorem a49640 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49640 ⟨trivial, a49639, trivial⟩

theorem a49641 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1241.g49641 ⟨trivial, trivial, trivial⟩

theorem a49642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1241.g49642 ⟨trivial, trivial, a49641, trivial⟩

theorem a49643 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1241.g49643 ⟨trivial, trivial, trivial⟩

theorem a49644 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1241.g49644 ⟨trivial, a49643, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49645 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1241.g49645 ⟨a49644, trivial, trivial, trivial, a49642, trivial⟩

theorem a49646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1241.g49646 ⟨a49645, a49640, trivial⟩

theorem a49647 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49647 ⟨trivial, a49646, trivial⟩

theorem a49648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49648 ⟨trivial, trivial, trivial, trivial⟩

theorem a49649 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1241.g49649 ⟨trivial, trivial, trivial⟩

theorem a49650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1241.g49650 ⟨trivial, trivial, trivial⟩

theorem a49651 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49651 ⟨trivial, a49650, trivial⟩

theorem a49652 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49652 ⟨trivial, trivial, trivial, trivial⟩

theorem a49653 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49653 ⟨trivial, a49652, trivial⟩

theorem a49654 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1241.g49654 ⟨trivial, a49653, trivial, trivial, trivial, trivial, trivial⟩

theorem a49655 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1241.g49655 ⟨a49654, a49651, a49649, trivial⟩

theorem a49656 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49656 ⟨trivial, a49655, trivial⟩

theorem a49657 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1241.g49657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49658 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49658 ⟨trivial, a49657, trivial⟩

theorem a49659 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1241.g49659 ⟨trivial, a49658, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49660 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1241.g49660 ⟨a49659, a49656, trivial, trivial, trivial, a49648, trivial⟩

theorem a49661 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1241.g49661 ⟨a49660, a49647, a49636, trivial⟩

theorem a49662 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49662 ⟨trivial, trivial, trivial, trivial⟩

theorem a49663 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49663 ⟨trivial, a49662, trivial⟩

theorem a49664 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1241.g49664 ⟨a49663, a49661, trivial⟩

theorem a49665 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1241.g49665 ⟨trivial, trivial, trivial⟩

theorem a49666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49666 ⟨trivial, a49665, trivial⟩

theorem a49667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49667 ⟨trivial, a49666, trivial⟩

theorem a49668 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1241.g49668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49669 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1241.g49669 ⟨a49668, a49667, trivial, trivial⟩

theorem a49670 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1241.g49670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49671 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1241.g49671 ⟨a49670, trivial, trivial, trivial⟩

theorem a49672 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1241.g49672 ⟨trivial, a49671, trivial⟩

theorem a49673 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1241.g49673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49674 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1241.g49674 ⟨a49673, a49672, trivial, a49669, trivial⟩

theorem a49675 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1241.g49675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49676 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1241.g49676 ⟨trivial, trivial, trivial, a49675, trivial⟩

theorem a49677 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49677 ⟨trivial, trivial, trivial, trivial⟩

theorem a49678 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49678 ⟨trivial, trivial, trivial, trivial⟩

theorem a49679 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1241.g49679 ⟨trivial, trivial, trivial, trivial⟩

theorem a49680 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49680 ⟨trivial, a49679, trivial⟩

theorem a49681 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1242.g49681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49682 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1242.g49682 ⟨a49681, a49680, a49678, trivial⟩

theorem a49683 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49683 ⟨trivial, a49682, trivial⟩

theorem a49684 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1242.g49684 ⟨trivial, a49683, trivial, a49677, trivial⟩

theorem a49685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1242.g49685 ⟨trivial, trivial, trivial⟩

theorem a49686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49686 ⟨trivial, a49685, trivial⟩

theorem a49687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49687 ⟨trivial, a49686, trivial⟩

theorem a49688 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1242.g49688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49689 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1242.g49689 ⟨a49688, a49687, trivial, trivial⟩

theorem a49690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1242.g49690 ⟨trivial, trivial, trivial⟩

theorem a49691 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49691 ⟨trivial, a49690, trivial⟩

theorem a49692 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1242.g49692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1242.g49693 ⟨a49692, a49691, trivial, trivial⟩

theorem a49694 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49694 ⟨trivial, a49693, trivial⟩

theorem a49695 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1242.g49695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49696 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1242.g49696 ⟨a49695, a49694, trivial, a49689, trivial⟩

theorem a49697 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49697 ⟨trivial, a49696, trivial⟩

theorem a49698 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1242.g49698 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49699 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1242.g49699 ⟨trivial, trivial, trivial, trivial⟩

theorem a49700 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1242.g49700 ⟨a49699, trivial⟩

theorem a49701 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1242.g49701 ⟨trivial, a49700, trivial, trivial, trivial⟩

theorem a49702 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1242.g49702 ⟨trivial, trivial, trivial, a49701, trivial⟩

theorem a49703 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1242.g49703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49704 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49704 ⟨trivial, a49703, trivial⟩

theorem a49705 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1242.g49705 ⟨trivial, a49704, trivial, trivial, trivial⟩

theorem a49706 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1242.g49706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49707 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49707 ⟨trivial, a49706, trivial⟩

theorem a49708 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1242.g49708 ⟨trivial, a49707, trivial, trivial, trivial, trivial⟩

theorem a49709 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1242.g49709 ⟨trivial, a49708, trivial⟩

theorem a49710 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1242.g49710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49711 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 10 158 Block1242.g49711 ⟨a49710, a49709, trivial, a49705, a49702, trivial, trivial, trivial, trivial, a49698, trivial⟩

theorem a49712 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block1242.g49712 ⟨a49711, a49697, trivial, a49684, a49676, trivial, trivial, trivial, a49674, trivial⟩

theorem a49713 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1242.g49713 ⟨a49712, a49664, trivial, a49619, trivial, trivial, a49608, trivial⟩

theorem a49714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1242.g49714 ⟨a49713, a49585, a49485, trivial⟩

theorem a49715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1242.g49715 ⟨trivial, trivial, trivial⟩

theorem a49716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1242.g49716 ⟨a49715, trivial⟩

theorem a49717 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1242.g49717 ⟨a49716, trivial⟩

theorem a49718 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1242.g49718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49719 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1242.g49719 ⟨a49718, trivial, trivial⟩

theorem a49720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1243.g49720 ⟨a49719, a49717, trivial⟩

theorem a49721 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1243.g49721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1243.g49722 ⟨a49721, trivial, trivial, trivial, trivial⟩

theorem a49723 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1243.g49723 ⟨a49722, a49720, trivial⟩

theorem a49724 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1243.g49724 ⟨trivial, trivial, trivial⟩

theorem a49725 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1243.g49725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1243.g49726 ⟨a49725, trivial, a49724, trivial⟩

theorem a49727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1243.g49727 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49728 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1243.g49728 ⟨a49727, trivial, trivial⟩

theorem a49729 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1243.g49729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49730 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1243.g49730 ⟨a49729, a49728, trivial⟩

theorem a49731 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49731 ⟨trivial, a49730, trivial⟩

theorem a49732 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1243.g49732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49733 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1243.g49733 ⟨trivial, trivial, trivial, trivial⟩

theorem a49734 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49734 ⟨trivial, a49733, trivial⟩

theorem a49735 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1243.g49735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49736 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1243.g49736 ⟨a49735, a49734, trivial, trivial, trivial, a49732, trivial⟩

theorem a49737 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1243.g49737 ⟨a49736, a49731, trivial, trivial, a49726, trivial⟩

theorem a49738 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1243.g49738 ⟨a49737, a49723, trivial⟩

theorem a49739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1243.g49739 ⟨trivial, trivial, trivial⟩

theorem a49740 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49740 ⟨trivial, a49739, trivial⟩

theorem a49741 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1243.g49741 ⟨a49740, trivial⟩

theorem a49742 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1243.g49742 ⟨trivial, trivial, trivial⟩

theorem a49743 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1243.g49743 ⟨trivial, trivial, trivial⟩

theorem a49744 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49744 ⟨trivial, a49743, trivial⟩

theorem a49745 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1243.g49745 ⟨trivial, a49744, a49742, trivial⟩

theorem a49746 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1243.g49746 ⟨a49745, a49741, a49738, trivial⟩

theorem a49747 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1243.g49747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49748 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1243.g49748 ⟨a49747, trivial, trivial, trivial, trivial⟩

theorem a49749 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49749 ⟨trivial, a49748, trivial⟩

theorem a49750 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1243.g49750 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49751 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49751 ⟨trivial, a49750, trivial⟩

theorem a49752 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1243.g49752 ⟨trivial, a49751, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49753 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1243.g49753 ⟨a49752, a49749, trivial, trivial, trivial⟩

theorem a49754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1243.g49754 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1243.g49755 ⟨trivial, trivial, trivial, trivial, trivial, a49754, trivial⟩

theorem a49756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1243.g49756 ⟨a49755, a49753, trivial⟩

theorem a49757 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1243.g49757 ⟨a49756, trivial⟩

theorem a49758 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1243.g49758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49759 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1243.g49759 ⟨trivial, a49758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
