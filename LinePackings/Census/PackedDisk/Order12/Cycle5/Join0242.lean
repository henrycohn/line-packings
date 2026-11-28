module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0968
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0969
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0970
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0971
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0241

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38720 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38720 ⟨trivial, a38719, trivial⟩

theorem a38721 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0968.g38721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38722 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0968.g38722 ⟨a38721, a38720, a38717, trivial, trivial⟩

theorem a38723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38723 ⟨trivial, a38722, trivial⟩

theorem a38724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0968.g38724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38725 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0968.g38725 ⟨a38724, a38723, a38714, trivial⟩

theorem a38726 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38726 ⟨trivial, a38725, trivial⟩

theorem a38727 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38727 ⟨trivial, a38726, trivial⟩

theorem a38728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0968.g38728 ⟨trivial, trivial, trivial⟩

theorem a38729 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38729 ⟨trivial, a38728, trivial⟩

theorem a38730 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0968.g38730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38731 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0968.g38731 ⟨a38730, a38729, trivial, trivial⟩

theorem a38732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0968.g38732 ⟨trivial, trivial, trivial⟩

theorem a38733 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38733 ⟨trivial, a38732, trivial⟩

theorem a38734 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0968.g38734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0968.g38735 ⟨a38734, a38733, trivial, trivial⟩

theorem a38736 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38736 ⟨trivial, a38735, trivial⟩

theorem a38737 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0968.g38737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38738 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0968.g38738 ⟨a38737, a38736, trivial, a38731, trivial⟩

theorem a38739 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38739 ⟨trivial, a38738, trivial⟩

theorem a38740 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0968.g38740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38741 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0968.g38741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38742 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38742 ⟨trivial, a38741, trivial⟩

theorem a38743 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0968.g38743 ⟨trivial, a38742, trivial, trivial, a38740, trivial⟩

theorem a38744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0968.g38744 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38745 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0968.g38745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38746 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38746 ⟨trivial, a38745, trivial⟩

theorem a38747 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0968.g38747 ⟨trivial, a38746, trivial, a38744, trivial⟩

theorem a38748 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38748 ⟨trivial, a38747, trivial⟩

theorem a38749 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38749 ⟨trivial, a38748, trivial⟩

theorem a38750 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0968.g38750 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38751 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38751 ⟨trivial, a38750, trivial⟩

theorem a38752 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0968.g38752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38753 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0968.g38753 ⟨a38752, a38751, a38749, trivial, trivial, trivial, trivial, a38743, trivial⟩

theorem a38754 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0968.g38754 ⟨a38753, a38739, a38727, trivial, trivial, trivial, a38710, trivial⟩

theorem a38755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0968.g38755 ⟨a38754, a38689, trivial, trivial, a38665, trivial⟩

theorem a38756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0968.g38756 ⟨a38755, a38618, trivial⟩

theorem a38757 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0968.g38757 ⟨trivial, trivial, trivial⟩

theorem a38758 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38758 ⟨trivial, a38757, trivial⟩

theorem a38759 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0968.g38759 ⟨trivial, a38758, trivial⟩

theorem a38760 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0969.g38760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0969.g38761 ⟨a38760, a38759, trivial, trivial⟩

theorem a38762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0969.g38762 ⟨a38761, trivial, trivial⟩

theorem a38763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0969.g38763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0969.g38764 ⟨a38763, a38762, trivial⟩

theorem a38765 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0969.g38765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38766 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0969.g38766 ⟨a38765, trivial, trivial, trivial, trivial, trivial⟩

theorem a38767 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0969.g38767 ⟨a38766, a38764, trivial⟩

theorem a38768 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38768 ⟨trivial, a38767, trivial⟩

theorem a38769 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0969.g38769 ⟨a38768, a38756, trivial⟩

theorem a38770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0969.g38770 ⟨trivial, trivial, trivial⟩

theorem a38771 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0969.g38771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38772 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38772 ⟨trivial, a38771, trivial⟩

theorem a38773 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0969.g38773 ⟨a38772, trivial⟩

theorem a38774 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0969.g38774 ⟨trivial, a38773, trivial, a38770, trivial⟩

theorem a38775 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0969.g38775 ⟨trivial, trivial, trivial⟩

theorem a38776 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38776 ⟨trivial, a38775, trivial⟩

theorem a38777 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0969.g38777 ⟨trivial, a38776, a38774, trivial⟩

theorem a38778 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0969.g38778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38779 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0969.g38779 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38780 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0969.g38780 ⟨trivial, trivial, trivial⟩

theorem a38781 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38781 ⟨trivial, a38780, trivial⟩

theorem a38782 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 71 Block0969.g38782 ⟨trivial, a38781, a38779, a38778, trivial, trivial, trivial, trivial⟩

theorem a38783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0969.g38783 ⟨a38782, a38777, trivial, trivial⟩

theorem a38784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0969.g38784 ⟨a38783, trivial, trivial⟩

theorem a38785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0969.g38785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0969.g38786 ⟨a38785, trivial, trivial⟩

theorem a38787 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0969.g38787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38788 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0969.g38788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38789 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0969.g38789 ⟨a38788, trivial, trivial⟩

theorem a38790 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38790 ⟨trivial, a38789, trivial⟩

theorem a38791 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0969.g38791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0969.g38792 ⟨a38791, a38790, a38787, trivial, trivial, a38786, trivial⟩

theorem a38793 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0969.g38793 ⟨a38792, a38784, trivial⟩

theorem a38794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0969.g38794 ⟨trivial, trivial, trivial⟩

theorem a38795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0969.g38795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38796 ⟨trivial, a38795, trivial⟩

theorem a38797 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38797 ⟨trivial, a38796, trivial⟩

theorem a38798 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0969.g38798 ⟨trivial, a38797, trivial, trivial⟩

theorem a38799 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0969.g38799 ⟨trivial, a38798, trivial⟩

theorem a38800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0970.g38800 ⟨trivial, trivial, trivial, trivial⟩

theorem a38801 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0970.g38801 ⟨a38800, trivial⟩

theorem a38802 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0970.g38802 ⟨trivial, a38801, trivial, trivial⟩

theorem a38803 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0970.g38803 ⟨trivial, trivial, a38802, trivial⟩

theorem a38804 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 239 Block0970.g38804 ⟨trivial, trivial, trivial, a38803, trivial, trivial, trivial, trivial, trivial⟩

theorem a38805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0970.g38805 ⟨a38804, a38799, trivial, trivial, a38794, trivial⟩

theorem a38806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0970.g38806 ⟨a38805, trivial, trivial⟩

theorem a38807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0970.g38807 ⟨trivial, trivial, trivial⟩

theorem a38808 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38808 ⟨trivial, a38807, trivial⟩

theorem a38809 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0970.g38809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0970.g38810 ⟨a38809, a38808, trivial, trivial⟩

theorem a38811 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0970.g38811 ⟨trivial, trivial, trivial⟩

theorem a38812 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38812 ⟨trivial, a38811, trivial⟩

theorem a38813 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0970.g38813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38814 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0970.g38814 ⟨a38813, a38812, trivial, trivial, trivial, a38810, trivial⟩

theorem a38815 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0970.g38815 ⟨a38814, a38806, trivial⟩

theorem a38816 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38816 ⟨trivial, a38815, trivial⟩

theorem a38817 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0970.g38817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38818 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0970.g38818 ⟨a38817, trivial, trivial⟩

theorem a38819 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0970.g38819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0970.g38820 ⟨a38819, trivial, trivial⟩

theorem a38821 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38821 ⟨trivial, a38820, trivial⟩

theorem a38822 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0970.g38822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0970.g38823 ⟨a38822, a38821, a38818, trivial⟩

theorem a38824 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0970.g38824 ⟨trivial, trivial, trivial, trivial⟩

theorem a38825 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38825 ⟨trivial, a38824, trivial⟩

theorem a38826 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0970.g38826 ⟨trivial, a38825, trivial, trivial, trivial⟩

theorem a38827 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0970.g38827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38828 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0970.g38828 ⟨a38827, trivial, trivial⟩

theorem a38829 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0970.g38829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0970.g38830 ⟨a38829, trivial, trivial⟩

theorem a38831 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38831 ⟨trivial, a38830, trivial⟩

theorem a38832 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0970.g38832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38833 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0970.g38833 ⟨a38832, a38831, a38828, trivial⟩

theorem a38834 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0970.g38834 ⟨trivial, a38833, trivial⟩

theorem a38835 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0970.g38835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38836 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0970.g38836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38837 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0970.g38837 ⟨trivial, trivial, trivial, a38836, trivial⟩

theorem a38838 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0970.g38838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0970.g38839 ⟨trivial, trivial, trivial, trivial⟩

theorem a38840 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38840 ⟨trivial, a38839, trivial⟩

theorem a38841 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0971.g38841 ⟨trivial, a38840, trivial, trivial, trivial⟩

theorem a38842 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38842 ⟨trivial, a38841, trivial⟩

theorem a38843 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0971.g38843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38844 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block0971.g38844 ⟨a38843, a38842, trivial, a38838, a38837, trivial, trivial, trivial, a38835, trivial⟩

theorem a38845 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0971.g38845 ⟨a38844, a38834, trivial, a38826, trivial, trivial, a38823, trivial⟩

theorem a38846 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0971.g38846 ⟨a38845, a38816, a38793, trivial⟩

theorem a38847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38847 ⟨trivial, trivial, trivial, trivial⟩

theorem a38848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0971.g38848 ⟨a38847, trivial, trivial⟩

theorem a38849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0971.g38849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38850 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0971.g38850 ⟨a38849, a38848, trivial⟩

theorem a38851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38851 ⟨trivial, trivial, trivial, trivial⟩

theorem a38852 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38852 ⟨trivial, trivial, trivial, trivial⟩

theorem a38853 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38853 ⟨trivial, a38852, trivial⟩

theorem a38854 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0971.g38854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38855 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0971.g38855 ⟨a38854, a38853, trivial, trivial, a38851, trivial⟩

theorem a38856 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0971.g38856 ⟨a38855, a38850, trivial⟩

theorem a38857 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38857 ⟨trivial, trivial, trivial, trivial⟩

theorem a38858 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0971.g38858 ⟨a38857, trivial, a38856, trivial⟩

theorem a38859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0971.g38859 ⟨trivial, trivial, trivial⟩

theorem a38860 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0971.g38860 ⟨trivial, trivial, a38859, trivial⟩

theorem a38861 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0971.g38861 ⟨trivial, trivial, trivial⟩

theorem a38862 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38862 ⟨trivial, a38861, trivial⟩

theorem a38863 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0971.g38863 ⟨trivial, a38862, a38860, trivial⟩

theorem a38864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38864 ⟨trivial, trivial, trivial, trivial⟩

theorem a38865 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0971.g38865 ⟨trivial, trivial, a38864, trivial⟩

theorem a38866 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0971.g38866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38867 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0971.g38867 ⟨a38866, a38865, trivial⟩

theorem a38868 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38868 ⟨trivial, a38867, trivial⟩

theorem a38869 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38869 ⟨trivial, trivial, trivial, trivial⟩

theorem a38870 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38870 ⟨trivial, trivial, trivial, trivial⟩

theorem a38871 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0971.g38871 ⟨trivial, a38870, trivial⟩

theorem a38872 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 87 Block0971.g38872 ⟨trivial, a38871, trivial, a38869, trivial, trivial, trivial, trivial⟩

theorem a38873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0971.g38873 ⟨a38872, a38868, a38863, trivial, trivial⟩

theorem a38874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0971.g38874 ⟨a38873, trivial, trivial⟩

theorem a38875 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0971.g38875 ⟨trivial, trivial, trivial, trivial⟩

theorem a38876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0971.g38876 ⟨trivial, trivial, a38875, trivial⟩

theorem a38877 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0971.g38877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0971.g38878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38879 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0971.g38879 ⟨a38878, a38877, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
