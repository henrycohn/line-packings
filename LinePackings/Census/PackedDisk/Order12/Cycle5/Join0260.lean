module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1040
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1041
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1042
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1043
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0259

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1040.g41600 ⟨trivial, trivial, trivial, trivial⟩

theorem a41601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1040.g41601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1040.g41602 ⟨a41601, trivial, trivial⟩

theorem a41603 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41603 ⟨trivial, a41602, trivial⟩

theorem a41604 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1040.g41604 ⟨trivial, a41603, trivial, trivial⟩

theorem a41605 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41605 ⟨trivial, a41604, trivial⟩

theorem a41606 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41606 ⟨trivial, a41605, trivial⟩

theorem a41607 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1040.g41607 ⟨trivial, trivial, trivial, trivial⟩

theorem a41608 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41608 ⟨trivial, a41607, trivial⟩

theorem a41609 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1040.g41609 ⟨trivial, a41608, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41610 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1040.g41610 ⟨a41609, a41606, trivial, trivial, a41600, trivial⟩

theorem a41611 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1040.g41611 ⟨a41610, a41599, trivial⟩

theorem a41612 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1040.g41612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41613 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1040.g41613 ⟨a41612, trivial, trivial, trivial⟩

theorem a41614 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1040.g41614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41615 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1040.g41615 ⟨a41614, a41613, trivial⟩

theorem a41616 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41616 ⟨trivial, a41615, trivial⟩

theorem a41617 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1040.g41617 ⟨trivial, trivial, trivial, trivial⟩

theorem a41618 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41618 ⟨trivial, a41617, trivial⟩

theorem a41619 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1040.g41619 ⟨trivial, a41618, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1040.g41620 ⟨a41619, a41616, trivial, trivial, trivial, trivial⟩

theorem a41621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1040.g41621 ⟨a41620, trivial, trivial⟩

theorem a41622 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1040.g41622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1040.g41623 ⟨a41622, trivial, trivial⟩

theorem a41624 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1040.g41624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1040.g41625 ⟨a41624, trivial, trivial⟩

theorem a41626 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41626 ⟨trivial, a41625, trivial⟩

theorem a41627 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1040.g41627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41628 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1040.g41628 ⟨a41627, a41626, trivial, trivial⟩

theorem a41629 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41629 ⟨trivial, a41628, trivial⟩

theorem a41630 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1040.g41630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1040.g41631 ⟨a41630, a41629, trivial, trivial, a41623, trivial⟩

theorem a41632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1040.g41632 ⟨a41631, a41621, trivial⟩

theorem a41633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1040.g41633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41634 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1040.g41634 ⟨a41633, trivial, trivial⟩

theorem a41635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1040.g41635 ⟨trivial, trivial, a41634, trivial⟩

theorem a41636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1040.g41636 ⟨trivial, trivial, trivial⟩

theorem a41637 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1040.g41637 ⟨trivial, a41636, trivial⟩

theorem a41638 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1040.g41638 ⟨trivial, a41637, trivial, trivial⟩

theorem a41639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1040.g41639 ⟨trivial, trivial, trivial⟩

theorem a41640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41640 ⟨trivial, a41639, trivial⟩

theorem a41641 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1041.g41641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1041.g41642 ⟨a41641, a41640, trivial, trivial⟩

theorem a41643 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41643 ⟨trivial, a41642, trivial⟩

theorem a41644 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1041.g41644 ⟨trivial, a41643, a41638, trivial⟩

theorem a41645 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41645 ⟨trivial, a41644, trivial⟩

theorem a41646 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1041.g41646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41647 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41647 ⟨trivial, a41646, trivial⟩

theorem a41648 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1041.g41648 ⟨trivial, a41647, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41649 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1041.g41649 ⟨a41648, a41645, trivial, trivial, a41635, trivial⟩

theorem a41650 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1041.g41650 ⟨a41649, a41632, trivial⟩

theorem a41651 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41651 ⟨trivial, a41650, trivial⟩

theorem a41652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1041.g41652 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1041.g41653 ⟨a41652, trivial, trivial⟩

theorem a41654 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41654 ⟨trivial, a41653, trivial⟩

theorem a41655 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1041.g41655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41656 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1041.g41656 ⟨a41655, trivial, trivial⟩

theorem a41657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41657 ⟨trivial, a41656, trivial⟩

theorem a41658 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41658 ⟨trivial, a41657, trivial⟩

theorem a41659 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1041.g41659 ⟨trivial, trivial, trivial, trivial⟩

theorem a41660 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41660 ⟨trivial, a41659, trivial⟩

theorem a41661 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1041.g41661 ⟨trivial, a41660, trivial, trivial, trivial, trivial, trivial⟩

theorem a41662 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1041.g41662 ⟨a41661, a41658, a41654, trivial⟩

theorem a41663 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1041.g41663 ⟨trivial, trivial, trivial, trivial⟩

theorem a41664 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41664 ⟨trivial, a41663, trivial⟩

theorem a41665 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1041.g41665 ⟨trivial, a41664, trivial, trivial, trivial, trivial, trivial⟩

theorem a41666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1041.g41666 ⟨a41665, trivial, trivial, trivial⟩

theorem a41667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1041.g41667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1041.g41668 ⟨a41667, trivial, trivial, trivial⟩

theorem a41669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41669 ⟨trivial, a41668, trivial⟩

theorem a41670 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41670 ⟨trivial, a41669, trivial⟩

theorem a41671 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1041.g41671 ⟨trivial, trivial, trivial⟩

theorem a41672 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1041.g41672 ⟨trivial, trivial, a41671, trivial, trivial, trivial, trivial, trivial⟩

theorem a41673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1041.g41673 ⟨a41672, a41670, trivial, trivial⟩

theorem a41674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41674 ⟨trivial, a41673, trivial⟩

theorem a41675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1041.g41675 ⟨trivial, trivial, trivial, trivial⟩

theorem a41676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1041.g41676 ⟨trivial, trivial, trivial, trivial⟩

theorem a41677 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41677 ⟨trivial, a41676, trivial⟩

theorem a41678 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1041.g41678 ⟨trivial, a41677, trivial, trivial, trivial⟩

theorem a41679 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1041.g41679 ⟨trivial, a41678, trivial⟩

theorem a41680 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1042.g41680 ⟨trivial, a41679, trivial, trivial, trivial, a41675, trivial⟩

theorem a41681 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1042.g41681 ⟨a41680, a41674, a41666, trivial⟩

theorem a41682 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1042.g41682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41683 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1042.g41683 ⟨a41682, trivial, trivial, trivial⟩

theorem a41684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41684 ⟨trivial, a41683, trivial⟩

theorem a41685 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41685 ⟨trivial, a41684, trivial⟩

theorem a41686 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1042.g41686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1042.g41687 ⟨a41686, a41685, trivial, trivial⟩

theorem a41688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1042.g41688 ⟨trivial, trivial, trivial, trivial⟩

theorem a41689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41689 ⟨trivial, a41688, trivial⟩

theorem a41690 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41690 ⟨trivial, a41689, trivial⟩

theorem a41691 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1042.g41691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1042.g41692 ⟨a41691, a41690, trivial, trivial⟩

theorem a41693 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41693 ⟨trivial, a41692, trivial⟩

theorem a41694 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1042.g41694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41695 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41695 ⟨trivial, a41694, trivial⟩

theorem a41696 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1042.g41696 ⟨trivial, a41695, trivial, trivial, trivial, trivial⟩

theorem a41697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1042.g41697 ⟨a41696, a41693, a41687, trivial⟩

theorem a41698 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41698 ⟨trivial, a41697, trivial⟩

theorem a41699 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1042.g41699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41700 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1042.g41700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41701 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1042.g41701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41702 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41702 ⟨trivial, a41701, trivial⟩

theorem a41703 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1042.g41703 ⟨trivial, a41702, trivial, a41700, trivial⟩

theorem a41704 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41704 ⟨trivial, a41703, trivial⟩

theorem a41705 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1042.g41705 ⟨trivial, a41704, trivial, trivial, trivial, a41699, trivial⟩

theorem a41706 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1042.g41706 ⟨a41705, a41698, a41681, trivial⟩

theorem a41707 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1042.g41707 ⟨a41706, trivial⟩

theorem a41708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1042.g41708 ⟨trivial, trivial, trivial, trivial⟩

theorem a41709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41709 ⟨trivial, a41708, trivial⟩

theorem a41710 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1042.g41710 ⟨trivial, a41709, trivial, trivial⟩

theorem a41711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1042.g41711 ⟨trivial, trivial, trivial, trivial⟩

theorem a41712 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1042.g41712 ⟨trivial, a41711, trivial⟩

theorem a41713 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1042.g41713 ⟨trivial, a41712, trivial, a41710, trivial⟩

theorem a41714 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1042.g41714 ⟨a41713, trivial⟩

theorem a41715 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1042.g41715 ⟨a41714, a41707, trivial, trivial, trivial, a41662, trivial⟩

theorem a41716 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1042.g41716 ⟨a41715, a41651, trivial, a41611, trivial⟩

theorem a41717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1042.g41717 ⟨a41716, trivial, trivial⟩

theorem a41718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1042.g41718 ⟨a41717, trivial, trivial⟩

theorem a41719 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1042.g41719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41720 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1043.g41720 ⟨a41719, trivial⟩

theorem a41721 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41721 ⟨trivial, a41720, trivial⟩

theorem a41722 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1043.g41722 ⟨trivial, a41721, trivial, trivial, trivial, trivial, trivial⟩

theorem a41723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1043.g41723 ⟨a41722, trivial, trivial⟩

theorem a41724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1043.g41724 ⟨a41723, trivial, trivial⟩

theorem a41725 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41725 ⟨trivial, a41724, trivial⟩

theorem a41726 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1043.g41726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1043.g41727 ⟨a41726, trivial, a41725, trivial⟩

theorem a41728 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1043.g41728 ⟨trivial, trivial, trivial, trivial⟩

theorem a41729 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41729 ⟨trivial, a41728, trivial⟩

theorem a41730 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41730 ⟨trivial, a41729, trivial⟩

theorem a41731 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1043.g41731 ⟨trivial, trivial, trivial, trivial⟩

theorem a41732 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41732 ⟨trivial, a41731, trivial⟩

theorem a41733 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1043.g41733 ⟨trivial, a41732, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1043.g41734 ⟨a41733, a41730, trivial, trivial, trivial⟩

theorem a41735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1043.g41735 ⟨a41734, trivial, trivial⟩

theorem a41736 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41736 ⟨trivial, a41735, trivial⟩

theorem a41737 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1043.g41737 ⟨trivial, trivial, trivial⟩

theorem a41738 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41738 ⟨trivial, a41737, trivial⟩

theorem a41739 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1043.g41739 ⟨trivial, a41738, trivial, trivial, trivial, trivial⟩

theorem a41740 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1043.g41740 ⟨a41739, a41736, trivial⟩

theorem a41741 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41741 ⟨trivial, a41740, trivial⟩

theorem a41742 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1043.g41742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41743 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1043.g41743 ⟨trivial, trivial, trivial⟩

theorem a41744 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1043.g41744 ⟨trivial, trivial, a41743, trivial⟩

theorem a41745 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41745 ⟨trivial, a41744, trivial⟩

theorem a41746 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1043.g41746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41747 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1043.g41747 ⟨trivial, a41746, trivial⟩

theorem a41748 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 767 Block1043.g41748 ⟨trivial, a41747, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41749 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1043.g41749 ⟨a41748, a41745, trivial, trivial, trivial, trivial, trivial, a41742, trivial⟩

theorem a41750 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1043.g41750 ⟨a41749, a41741, trivial, trivial, a41727, trivial⟩

theorem a41751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1043.g41751 ⟨a41750, trivial, trivial⟩

theorem a41752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1043.g41752 ⟨trivial, trivial, trivial⟩

theorem a41753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1043.g41753 ⟨trivial, trivial, a41752, trivial⟩

theorem a41754 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1043.g41754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1043.g41755 ⟨a41754, trivial, trivial⟩

theorem a41756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1043.g41756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41757 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1043.g41757 ⟨a41756, a41755, trivial⟩

theorem a41758 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1043.g41758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41759 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1043.g41759 ⟨a41758, a41757, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
