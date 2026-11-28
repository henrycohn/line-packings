module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1868
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1869
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1870
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1871
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0466

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74720 ⟨a74719, trivial, trivial⟩

theorem a74721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1868.g74721 ⟨a74720, a74699, trivial⟩

theorem a74722 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1868.g74722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74723 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1868.g74723 ⟨trivial, trivial, a74722, trivial⟩

theorem a74724 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74724 ⟨trivial, a74723, trivial⟩

theorem a74725 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1868.g74725 ⟨trivial, a74724, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1868.g74726 ⟨a74725, trivial, trivial, trivial, trivial, trivial⟩

theorem a74727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74727 ⟨a74726, trivial, trivial⟩

theorem a74728 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1868.g74728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74729 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74729 ⟨a74728, trivial, trivial⟩

theorem a74730 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74730 ⟨trivial, a74729, trivial⟩

theorem a74731 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1868.g74731 ⟨trivial, a74730, trivial, trivial, trivial, trivial⟩

theorem a74732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1868.g74732 ⟨a74731, a74727, trivial⟩

theorem a74733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1868.g74733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74734 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74734 ⟨a74733, trivial, trivial⟩

theorem a74735 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1868.g74735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74736 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1868.g74736 ⟨a74735, trivial, a74734, trivial⟩

theorem a74737 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1868.g74737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74738 ⟨a74737, trivial, trivial⟩

theorem a74739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74739 ⟨trivial, a74738, trivial⟩

theorem a74740 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1868.g74740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74741 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1868.g74741 ⟨a74740, a74739, trivial, trivial⟩

theorem a74742 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74742 ⟨trivial, a74741, trivial⟩

theorem a74743 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74743 ⟨trivial, a74742, trivial⟩

theorem a74744 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1868.g74744 ⟨trivial, a74743, trivial, trivial, trivial⟩

theorem a74745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1868.g74745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74746 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1868.g74746 ⟨a74745, trivial, trivial⟩

theorem a74747 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1868.g74747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74748 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1868.g74748 ⟨a74747, a74746, trivial⟩

theorem a74749 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74749 ⟨trivial, a74748, trivial⟩

theorem a74750 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1868.g74750 ⟨trivial, trivial, trivial, trivial⟩

theorem a74751 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1868.g74751 ⟨trivial, trivial, trivial, a74750, trivial⟩

theorem a74752 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1868.g74752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74753 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1868.g74753 ⟨a74752, trivial⟩

theorem a74754 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1868.g74754 ⟨trivial, trivial, trivial, a74753, trivial⟩

theorem a74755 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1868.g74755 ⟨trivial, trivial, trivial, trivial⟩

theorem a74756 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74756 ⟨trivial, a74755, trivial⟩

theorem a74757 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1868.g74757 ⟨trivial, a74756, trivial, trivial, trivial⟩

theorem a74758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1868.g74758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74759 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1868.g74759 ⟨trivial, a74758, trivial⟩

theorem a74760 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1869.g74760 ⟨trivial, a74759, a74757, trivial⟩

theorem a74761 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1869.g74761 ⟨a74760, trivial⟩

theorem a74762 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1869.g74762 ⟨trivial, a74761, trivial, trivial, trivial⟩

theorem a74763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1869.g74763 ⟨trivial, trivial, trivial, trivial⟩

theorem a74764 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1869.g74764 ⟨trivial, a74763, trivial⟩

theorem a74765 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1869.g74765 ⟨trivial, a74764, trivial, trivial⟩

theorem a74766 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1869.g74766 ⟨trivial, trivial, a74765, trivial⟩

theorem a74767 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1869.g74767 ⟨trivial, a74766, trivial⟩

theorem a74768 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1869.g74768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74769 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1869.g74769 ⟨a74768, a74767, trivial, a74762, a74754, trivial, trivial, a74751, trivial⟩

theorem a74770 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1869.g74770 ⟨a74769, a74749, a74744, trivial, trivial, a74736, trivial⟩

theorem a74771 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1869.g74771 ⟨a74770, trivial, trivial, a74732, trivial⟩

theorem a74772 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1869.g74772 ⟨a74771, a74721, trivial⟩

theorem a74773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1869.g74773 ⟨trivial, trivial, trivial, trivial⟩

theorem a74774 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1869.g74774 ⟨a74773, trivial⟩

theorem a74775 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1869.g74775 ⟨trivial, a74774, trivial, trivial, trivial⟩

theorem a74776 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1869.g74776 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74777 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1869.g74777 ⟨a74776, a74775, trivial⟩

theorem a74778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1869.g74778 ⟨trivial, trivial, trivial, trivial⟩

theorem a74779 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1869.g74779 ⟨trivial, trivial, trivial, a74778, trivial⟩

theorem a74780 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1869.g74780 ⟨trivial, trivial, a74779, trivial⟩

theorem a74781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1869.g74781 ⟨trivial, trivial, trivial, trivial⟩

theorem a74782 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1869.g74782 ⟨trivial, trivial, trivial, a74781, trivial⟩

theorem a74783 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1869.g74783 ⟨trivial, trivial, a74782, trivial⟩

theorem a74784 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1869.g74784 ⟨trivial, a74783, trivial⟩

theorem a74785 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1869.g74785 ⟨trivial, trivial, trivial, trivial⟩

theorem a74786 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1869.g74786 ⟨a74785, trivial⟩

theorem a74787 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1869.g74787 ⟨a74786, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74788 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1869.g74788 ⟨a74787, a74784, trivial, trivial, trivial, a74780, trivial⟩

theorem a74789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1869.g74789 ⟨a74788, a74777, trivial, trivial⟩

theorem a74790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1869.g74790 ⟨a74789, trivial, trivial⟩

theorem a74791 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1869.g74791 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1869.g74792 ⟨a74791, trivial, trivial⟩

theorem a74793 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1869.g74793 ⟨trivial, trivial, trivial⟩

theorem a74794 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1869.g74794 ⟨trivial, a74793, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1869.g74795 ⟨a74794, trivial, trivial, trivial, a74792, trivial⟩

theorem a74796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1869.g74796 ⟨a74795, a74790, trivial⟩

theorem a74797 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1869.g74797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1869.g74798 ⟨a74797, trivial, trivial, trivial, trivial, trivial⟩

theorem a74799 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1869.g74799 ⟨a74798, trivial, trivial⟩

theorem a74800 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1870.g74800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1870.g74801 ⟨a74800, a74799, trivial⟩

theorem a74802 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74802 ⟨trivial, a74801, trivial⟩

theorem a74803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1870.g74803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74804 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74804 ⟨a74803, trivial, trivial⟩

theorem a74805 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1870.g74805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74806 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1870.g74806 ⟨a74805, trivial, a74804, trivial⟩

theorem a74807 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1870.g74807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74808 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74808 ⟨a74807, trivial, trivial⟩

theorem a74809 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1870.g74809 ⟨trivial, trivial, a74808, trivial⟩

theorem a74810 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74810 ⟨trivial, a74809, trivial⟩

theorem a74811 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1870.g74811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74812 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1870.g74812 ⟨trivial, trivial, trivial, trivial⟩

theorem a74813 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1870.g74813 ⟨trivial, trivial, trivial, a74812, trivial⟩

theorem a74814 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74814 ⟨trivial, a74813, trivial⟩

theorem a74815 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1870.g74815 ⟨trivial, a74814, trivial, trivial, trivial, trivial, trivial, trivial, a74811, trivial⟩

theorem a74816 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1870.g74816 ⟨a74815, a74810, trivial, trivial, trivial, a74806, trivial⟩

theorem a74817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1870.g74817 ⟨a74816, a74802, a74796, trivial⟩

theorem a74818 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1870.g74818 ⟨trivial, trivial, trivial⟩

theorem a74819 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74819 ⟨trivial, a74818, trivial⟩

theorem a74820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1870.g74820 ⟨trivial, a74819, trivial, trivial, trivial⟩

theorem a74821 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74821 ⟨a74820, trivial, trivial⟩

theorem a74822 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74822 ⟨trivial, a74821, trivial⟩

theorem a74823 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1870.g74823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74824 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1870.g74824 ⟨a74823, a74822, trivial⟩

theorem a74825 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1870.g74825 ⟨trivial, trivial, trivial, trivial⟩

theorem a74826 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74826 ⟨a74825, trivial, trivial⟩

theorem a74827 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1870.g74827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74828 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74828 ⟨a74827, trivial, trivial⟩

theorem a74829 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74829 ⟨trivial, a74828, trivial⟩

theorem a74830 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1870.g74830 ⟨trivial, trivial, trivial, trivial⟩

theorem a74831 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74831 ⟨trivial, a74830, trivial⟩

theorem a74832 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1870.g74832 ⟨trivial, a74831, trivial, trivial, trivial, trivial, trivial⟩

theorem a74833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1870.g74833 ⟨a74832, a74829, trivial, trivial, trivial⟩

theorem a74834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1870.g74834 ⟨a74833, trivial, trivial⟩

theorem a74835 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74835 ⟨trivial, a74834, trivial⟩

theorem a74836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1870.g74836 ⟨trivial, trivial, trivial, trivial⟩

theorem a74837 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1870.g74837 ⟨trivial, trivial, trivial, trivial⟩

theorem a74838 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74838 ⟨trivial, a74837, trivial⟩

theorem a74839 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1870.g74839 ⟨trivial, a74838, trivial⟩

theorem a74840 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1871.g74840 ⟨trivial, a74839, trivial, trivial, a74836, trivial⟩

theorem a74841 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1871.g74841 ⟨a74840, a74835, trivial⟩

theorem a74842 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74842 ⟨trivial, a74841, trivial⟩

theorem a74843 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1871.g74843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74844 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1871.g74844 ⟨a74843, a74842, a74826, a74824, trivial⟩

theorem a74845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1871.g74845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74846 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1871.g74846 ⟨a74845, trivial⟩

theorem a74847 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1871.g74847 ⟨trivial, a74846, trivial, trivial⟩

theorem a74848 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74848 ⟨trivial, a74847, trivial⟩

theorem a74849 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1871.g74849 ⟨trivial, trivial, trivial, trivial⟩

theorem a74850 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1871.g74850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1871.g74851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74852 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1871.g74852 ⟨trivial, trivial, a74851, trivial⟩

theorem a74853 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1871.g74853 ⟨trivial, trivial, trivial, a74852, trivial⟩

theorem a74854 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74854 ⟨trivial, a74853, trivial⟩

theorem a74855 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1871.g74855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74856 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1871.g74856 ⟨a74855, a74854, trivial, a74850, trivial⟩

theorem a74857 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74857 ⟨trivial, a74856, trivial⟩

theorem a74858 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1871.g74858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74859 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1871.g74859 ⟨a74858, trivial⟩

theorem a74860 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1871.g74860 ⟨a74859, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74861 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1871.g74861 ⟨a74860, a74857, trivial, trivial, trivial, a74849, trivial⟩

theorem a74862 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1871.g74862 ⟨a74861, a74848, trivial, trivial⟩

theorem a74863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1871.g74863 ⟨a74862, trivial, trivial⟩

theorem a74864 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1871.g74864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74865 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1871.g74865 ⟨a74864, trivial, trivial, trivial, trivial⟩

theorem a74866 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1871.g74866 ⟨a74865, a74863, trivial⟩

theorem a74867 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1871.g74867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74868 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1871.g74868 ⟨a74867, trivial, trivial⟩

theorem a74869 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1871.g74869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74870 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1871.g74870 ⟨a74869, trivial, a74868, trivial⟩

theorem a74871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1871.g74871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74872 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1871.g74872 ⟨a74871, trivial, trivial⟩

theorem a74873 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74873 ⟨trivial, a74872, trivial⟩

theorem a74874 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74874 ⟨trivial, a74873, trivial⟩

theorem a74875 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1871.g74875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74876 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1871.g74876 ⟨trivial, trivial, trivial, trivial⟩

theorem a74877 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1871.g74877 ⟨trivial, trivial, a74876, trivial⟩

theorem a74878 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1871.g74878 ⟨trivial, a74877, trivial⟩

theorem a74879 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1871.g74879 ⟨trivial, a74878, trivial, trivial, trivial, trivial, trivial, a74875, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
