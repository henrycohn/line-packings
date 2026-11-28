module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1516
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1517
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1518
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1519
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0372
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0374
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0375
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0377
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0378

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60640 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1516.g60640 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1516.g60641 ⟨a60640, a60639, trivial, trivial, trivial⟩

theorem a60642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1516.g60642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60643 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1516.g60643 ⟨a60642, a60641, trivial⟩

theorem a60644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60644 ⟨trivial, a60643, trivial⟩

theorem a60645 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60645 ⟨trivial, a60644, trivial⟩

theorem a60646 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1516.g60646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1516.g60647 ⟨a60646, a60645, trivial⟩

theorem a60648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60648 ⟨trivial, a60647, trivial⟩

theorem a60649 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1516.g60649 ⟨trivial, trivial, trivial, trivial⟩

theorem a60650 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60650 ⟨trivial, a60649, trivial⟩

theorem a60651 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1516.g60651 ⟨trivial, a60650, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60652 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1516.g60652 ⟨a60651, a60648, a60636, trivial, trivial⟩

theorem a60653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1516.g60653 ⟨trivial, trivial, trivial⟩

theorem a60654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60654 ⟨trivial, a60653, trivial⟩

theorem a60655 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60655 ⟨trivial, a60654, trivial⟩

theorem a60656 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60656 ⟨trivial, a60655, trivial⟩

theorem a60657 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60657 ⟨trivial, a60656, trivial⟩

theorem a60658 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1516.g60658 ⟨trivial, a60657, trivial, trivial⟩

theorem a60659 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1516.g60659 ⟨trivial, trivial, trivial⟩

theorem a60660 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60660 ⟨trivial, a60659, trivial⟩

theorem a60661 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60661 ⟨trivial, a60660, trivial⟩

theorem a60662 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60662 ⟨trivial, a60661, trivial⟩

theorem a60663 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60663 ⟨trivial, a60662, trivial⟩

theorem a60664 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1516.g60664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60665 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1516.g60665 ⟨a60664, a60663, a60658, trivial, trivial⟩

theorem a60666 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60666 ⟨trivial, a60665, trivial⟩

theorem a60667 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1516.g60667 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60668 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1516.g60668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60669 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60669 ⟨trivial, a60668, trivial⟩

theorem a60670 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1516.g60670 ⟨trivial, a60669, trivial, trivial, trivial, trivial, trivial, trivial, a60667, trivial⟩

theorem a60671 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1516.g60671 ⟨a60670, a60666, trivial, trivial, a60652, trivial⟩

theorem a60672 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1516.g60672 ⟨trivial, trivial, trivial, trivial⟩

theorem a60673 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60673 ⟨trivial, a60672, trivial⟩

theorem a60674 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1516.g60674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60675 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1516.g60675 ⟨a60674, a60673, trivial, trivial⟩

theorem a60676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60676 ⟨trivial, a60675, trivial⟩

theorem a60677 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1516.g60677 ⟨a60676, trivial⟩

theorem a60678 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1516.g60678 ⟨trivial, a60677, trivial, trivial⟩

theorem a60679 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1516.g60679 ⟨trivial, a60678, trivial⟩

theorem a60680 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1517.g60680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60681 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1517.g60681 ⟨a60680, trivial, trivial⟩

theorem a60682 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1517.g60682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1517.g60683 ⟨a60682, a60681, trivial⟩

theorem a60684 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60684 ⟨trivial, a60683, trivial⟩

theorem a60685 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1517.g60685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60686 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1517.g60686 ⟨a60685, a60684, trivial, trivial, trivial⟩

theorem a60687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1517.g60687 ⟨trivial, trivial, trivial⟩

theorem a60688 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1517.g60688 ⟨trivial, trivial, trivial⟩

theorem a60689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60689 ⟨trivial, a60688, trivial⟩

theorem a60690 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60690 ⟨trivial, a60689, trivial⟩

theorem a60691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 9 Block1517.g60691 ⟨trivial, a60690, a60687, trivial, trivial⟩

theorem a60692 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60692 ⟨trivial, a60691, trivial⟩

theorem a60693 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1517.g60693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60694 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1517.g60694 ⟨a60693, a60692, a60686, trivial⟩

theorem a60695 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60695 ⟨trivial, a60694, trivial⟩

theorem a60696 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1517.g60696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60697 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1517.g60697 ⟨a60696, a60695, trivial, trivial⟩

theorem a60698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1517.g60698 ⟨trivial, trivial, trivial⟩

theorem a60699 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1517.g60699 ⟨trivial, trivial, a60698, trivial⟩

theorem a60700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1517.g60700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1517.g60701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60702 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1517.g60702 ⟨a60701, trivial, a60700, trivial⟩

theorem a60703 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1517.g60703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1517.g60704 ⟨a60703, a60702, trivial⟩

theorem a60705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1517.g60705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1517.g60706 ⟨a60705, a60704, trivial⟩

theorem a60707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1517.g60707 ⟨trivial, trivial, trivial, trivial⟩

theorem a60708 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1517.g60708 ⟨trivial, trivial, trivial, trivial, trivial, a60707, trivial⟩

theorem a60709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1517.g60709 ⟨a60708, a60706, trivial⟩

theorem a60710 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60710 ⟨trivial, a60709, trivial⟩

theorem a60711 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1517.g60711 ⟨trivial, trivial, trivial⟩

theorem a60712 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60712 ⟨trivial, a60711, trivial⟩

theorem a60713 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1517.g60713 ⟨trivial, trivial, trivial, trivial⟩

theorem a60714 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60714 ⟨trivial, a60713, trivial⟩

theorem a60715 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1517.g60715 ⟨trivial, a60714, trivial, trivial, trivial, trivial, a60712, trivial⟩

theorem a60716 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1517.g60716 ⟨a60715, a60710, a60699, trivial, trivial⟩

theorem a60717 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1517.g60717 ⟨trivial, trivial, trivial⟩

theorem a60718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60718 ⟨trivial, a60717, trivial⟩

theorem a60719 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1517.g60719 ⟨trivial, a60718, trivial⟩

theorem a60720 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60720 ⟨trivial, a60719, trivial⟩

theorem a60721 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1518.g60721 ⟨trivial, a60720, trivial, trivial⟩

theorem a60722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1518.g60722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1518.g60723 ⟨a60722, trivial, trivial⟩

theorem a60724 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60725 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1518.g60725 ⟨a60724, a60723, trivial⟩

theorem a60726 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1518.g60726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60727 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1518.g60727 ⟨a60726, a60725, trivial⟩

theorem a60728 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60728 ⟨trivial, a60727, trivial⟩

theorem a60729 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1518.g60729 ⟨trivial, trivial, trivial, trivial⟩

theorem a60730 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1518.g60730 ⟨trivial, trivial, a60729, trivial, trivial, trivial, trivial, trivial⟩

theorem a60731 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1518.g60731 ⟨a60730, a60728, a60721, trivial, trivial⟩

theorem a60732 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60732 ⟨trivial, a60731, trivial⟩

theorem a60733 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60734 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60735 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60735 ⟨trivial, a60734, trivial⟩

theorem a60736 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1518.g60736 ⟨trivial, a60735, trivial, trivial, trivial, trivial, trivial, a60733, trivial⟩

theorem a60737 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1518.g60737 ⟨a60736, a60732, trivial, trivial, a60716, trivial⟩

theorem a60738 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60739 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60739 ⟨trivial, a60738, trivial⟩

theorem a60740 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1518.g60740 ⟨a60739, a60737, trivial⟩

theorem a60741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60741 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1518.g60742 ⟨trivial, trivial, a60741, trivial⟩

theorem a60743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60743 ⟨trivial, a60742, trivial⟩

theorem a60744 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60744 ⟨trivial, a60743, trivial⟩

theorem a60745 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1518.g60745 ⟨trivial, trivial, a60744, trivial⟩

theorem a60746 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60746 ⟨trivial, a60745, trivial⟩

theorem a60747 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1518.g60747 ⟨trivial, a60746, trivial, trivial, trivial, trivial⟩

theorem a60748 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1518.g60748 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60749 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60749 ⟨trivial, a60748, trivial⟩

theorem a60750 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1518.g60750 ⟨trivial, a60749, trivial, trivial, trivial, a60747, trivial⟩

theorem a60751 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1518.g60751 ⟨trivial, trivial, trivial, trivial⟩

theorem a60752 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60752 ⟨trivial, a60751, trivial⟩

theorem a60753 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1518.g60753 ⟨trivial, a60752, trivial, trivial, trivial, trivial⟩

theorem a60754 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1518.g60754 ⟨trivial, trivial, trivial, trivial⟩

theorem a60755 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60755 ⟨trivial, a60754, trivial⟩

theorem a60756 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1518.g60756 ⟨trivial, a60755, trivial, trivial, trivial, trivial⟩

theorem a60757 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1518.g60757 ⟨trivial, a60756, trivial⟩

theorem a60758 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1518.g60758 ⟨trivial, a60757, trivial, a60753, trivial⟩

theorem a60759 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1518.g60759 ⟨a60758, trivial⟩

theorem a60760 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1519.g60760 ⟨trivial, a60759, trivial, trivial⟩

theorem a60761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1519.g60761 ⟨trivial, trivial, trivial⟩

theorem a60762 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60762 ⟨trivial, a60761, trivial⟩

theorem a60763 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1519.g60763 ⟨trivial, trivial, a60762, trivial⟩

theorem a60764 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60764 ⟨trivial, a60763, trivial⟩

theorem a60765 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1519.g60765 ⟨trivial, a60764, trivial, trivial, trivial, trivial⟩

theorem a60766 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1519.g60766 ⟨trivial, trivial, trivial, trivial⟩

theorem a60767 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1519.g60767 ⟨trivial, trivial, trivial, trivial⟩

theorem a60768 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60768 ⟨trivial, a60767, trivial⟩

theorem a60769 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1519.g60769 ⟨trivial, a60768, a60766, trivial, trivial, trivial⟩

theorem a60770 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60770 ⟨trivial, a60769, trivial⟩

theorem a60771 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1519.g60771 ⟨trivial, a60770, trivial, trivial, trivial, a60765, trivial⟩

theorem a60772 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60772 ⟨trivial, a60771, trivial⟩

theorem a60773 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1519.g60773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60774 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1519.g60774 ⟨a60773, trivial⟩

theorem a60775 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 127 Block1519.g60775 ⟨a60774, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60776 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 94 Block1519.g60776 ⟨a60775, a60772, trivial, a60760, trivial, trivial, trivial, trivial, a60750, trivial⟩

theorem a60777 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 78 Block1519.g60777 ⟨a60776, a60740, trivial, a60697, a60679, trivial, trivial, trivial, a60671, trivial⟩

theorem a60778 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1519.g60778 ⟨a60777, a60631, trivial, a60493, trivial, trivial, trivial, a60460, trivial⟩

theorem a60779 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1519.g60779 ⟨a60778, a60329, trivial, trivial, trivial, a60097, trivial⟩

theorem a60780 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1519.g60780 ⟨a60779, a59849, a59590, trivial⟩

theorem a60781 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1519.g60781 ⟨trivial, trivial, trivial⟩

theorem a60782 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1519.g60782 ⟨trivial, trivial, trivial, a60781, trivial⟩

theorem a60783 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1519.g60783 ⟨a60782, trivial, trivial⟩

theorem a60784 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1519.g60784 ⟨trivial, trivial, trivial, trivial⟩

theorem a60785 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1519.g60785 ⟨a60784, trivial⟩

theorem a60786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1519.g60786 ⟨trivial, a60785, trivial, trivial⟩

theorem a60787 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1519.g60787 ⟨a60786, trivial⟩

theorem a60788 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1519.g60788 ⟨a60787, trivial⟩

theorem a60789 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60789 ⟨trivial, a60788, trivial⟩

theorem a60790 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1519.g60790 ⟨trivial, trivial, trivial⟩

theorem a60791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1519.g60791 ⟨trivial, trivial, trivial, trivial, a60790, trivial⟩

theorem a60792 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1519.g60792 ⟨a60791, trivial, trivial, trivial⟩

theorem a60793 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1519.g60793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1519.g60794 ⟨a60793, trivial, trivial, trivial, trivial⟩

theorem a60795 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1519.g60795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60796 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1519.g60796 ⟨trivial, a60795, trivial⟩

theorem a60797 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1519.g60797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60798 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1519.g60798 ⟨trivial, trivial, trivial, trivial, trivial, a60797, trivial⟩

theorem a60799 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1519.g60799 ⟨a60798, a60796, trivial, trivial, a60794, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
