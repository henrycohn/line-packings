module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0568
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0569
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0570
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0571
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0141

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a22720 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block0568.g22720 ⟨trivial, trivial, a22719, trivial, trivial, trivial⟩

theorem a22721 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0568.g22721 ⟨a22720, a22718, trivial, a22716, trivial⟩

theorem a22722 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0568.g22722 ⟨a22721, a22714, trivial⟩

theorem a22723 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0568.g22723 ⟨trivial, trivial, trivial⟩

theorem a22724 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0568.g22724 ⟨a22723, trivial⟩

theorem a22725 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0568.g22725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22726 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0568.g22726 ⟨a22725, a22724, trivial⟩

theorem a22727 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0568.g22727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22728 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0568.g22728 ⟨a22727, a22726, trivial⟩

theorem a22729 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0568.g22729 ⟨a22728, trivial⟩

theorem a22730 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0568.g22730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22731 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0568.g22731 ⟨a22730, trivial, trivial⟩

theorem a22732 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0568.g22732 ⟨trivial, trivial, trivial⟩

theorem a22733 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0568.g22733 ⟨trivial, a22732, trivial⟩

theorem a22734 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0568.g22734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22735 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0568.g22735 ⟨a22734, a22733, a22731, trivial⟩

theorem a22736 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0568.g22736 ⟨trivial, trivial, trivial⟩

theorem a22737 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0568.g22737 ⟨trivial, a22736, trivial⟩

theorem a22738 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0568.g22738 ⟨trivial, a22737, trivial, trivial⟩

theorem a22739 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0568.g22739 ⟨trivial, trivial, trivial⟩

theorem a22740 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0568.g22740 ⟨trivial, trivial, trivial⟩

theorem a22741 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0568.g22741 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22742 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0568.g22742 ⟨a22741, a22740, a22739, trivial⟩

theorem a22743 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0568.g22743 ⟨a22742, trivial⟩

theorem a22744 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0568.g22744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22745 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0568.g22745 ⟨trivial, trivial, trivial, trivial⟩

theorem a22746 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0568.g22746 ⟨trivial, a22745, trivial⟩

theorem a22747 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0568.g22747 ⟨trivial, a22746, trivial, trivial⟩

theorem a22748 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0568.g22748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22749 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0568.g22749 ⟨a22748, trivial⟩

theorem a22750 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block0568.g22750 ⟨trivial, a22749, a22747, trivial, trivial, trivial, a22744, trivial⟩

theorem a22751 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0568.g22751 ⟨a22750, a22743, a22738, trivial, trivial, a22735, trivial⟩

theorem a22752 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0568.g22752 ⟨a22751, a22729, a22722, trivial⟩

theorem a22753 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0568.g22753 ⟨trivial, trivial, trivial, trivial⟩

theorem a22754 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0568.g22754 ⟨trivial, a22753, trivial⟩

theorem a22755 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0568.g22755 ⟨a22754, trivial⟩

theorem a22756 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0568.g22756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22757 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0568.g22757 ⟨a22756, trivial, trivial, trivial⟩

theorem a22758 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0568.g22758 ⟨trivial, trivial, trivial, trivial⟩

theorem a22759 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0568.g22759 ⟨trivial, a22758, trivial⟩

theorem a22760 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0569.g22760 ⟨trivial, a22759, a22757, trivial⟩

theorem a22761 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0569.g22761 ⟨a22760, a22755, a22752, trivial⟩

theorem a22762 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0569.g22762 ⟨trivial, trivial, trivial, trivial⟩

theorem a22763 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0569.g22763 ⟨trivial, trivial, a22762, trivial⟩

theorem a22764 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0569.g22764 ⟨trivial, trivial, trivial, trivial⟩

theorem a22765 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22765 ⟨trivial, a22764, trivial⟩

theorem a22766 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0569.g22766 ⟨trivial, a22765, a22763, trivial, trivial⟩

theorem a22767 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0569.g22767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22768 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0569.g22768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22769 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0569.g22769 ⟨a22768, a22767, trivial⟩

theorem a22770 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0569.g22770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22771 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0569.g22771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22772 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0569.g22772 ⟨a22771, trivial, trivial, trivial, trivial, trivial⟩

theorem a22773 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22773 ⟨trivial, a22772, trivial⟩

theorem a22774 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0569.g22774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22775 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0569.g22775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a22774, trivial⟩

theorem a22776 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0569.g22776 ⟨a22775, a22773, trivial, a22770, trivial⟩

theorem a22777 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22777 ⟨trivial, a22776, trivial⟩

theorem a22778 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0569.g22778 ⟨trivial, trivial, trivial, trivial⟩

theorem a22779 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0569.g22779 ⟨a22778, a22777, a22769, trivial⟩

theorem a22780 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0569.g22780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22781 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22781 ⟨trivial, a22780, trivial⟩

theorem a22782 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0569.g22782 ⟨trivial, a22781, trivial, trivial, trivial, trivial⟩

theorem a22783 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0569.g22783 ⟨trivial, trivial, a22782, trivial⟩

theorem a22784 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0569.g22784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22785 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0569.g22785 ⟨trivial, trivial, trivial, trivial⟩

theorem a22786 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0569.g22786 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22787 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0569.g22787 ⟨a22786, trivial⟩

theorem a22788 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0569.g22788 ⟨trivial, a22787, a22785, trivial⟩

theorem a22789 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0569.g22789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22790 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0569.g22790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22791 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22791 ⟨trivial, a22790, trivial⟩

theorem a22792 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0569.g22792 ⟨trivial, a22791, trivial, a22789, trivial⟩

theorem a22793 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0569.g22793 ⟨trivial, a22792, trivial⟩

theorem a22794 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0569.g22794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22795 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0569.g22795 ⟨a22794, a22793, a22788, a22784, a22783, trivial⟩

theorem a22796 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0569.g22796 ⟨a22795, a22779, a22766, trivial⟩

theorem a22797 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0569.g22797 ⟨a22796, trivial⟩

theorem a22798 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0569.g22798 ⟨trivial, trivial, trivial⟩

theorem a22799 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0569.g22799 ⟨trivial, a22798, trivial, trivial, trivial, trivial⟩

theorem a22800 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0570.g22800 ⟨a22799, trivial, trivial, trivial⟩

theorem a22801 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0570.g22801 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22802 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0570.g22802 ⟨a22801, trivial, a22800, trivial⟩

theorem a22803 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22804 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0570.g22804 ⟨trivial, trivial, trivial, a22803, trivial⟩

theorem a22805 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22806 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0570.g22806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22807 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0570.g22807 ⟨trivial, trivial, a22806, trivial⟩

theorem a22808 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22808 ⟨trivial, a22807, trivial⟩

theorem a22809 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0570.g22809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22810 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0570.g22810 ⟨a22809, a22808, a22805, trivial, trivial, trivial, a22804, trivial⟩

theorem a22811 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0570.g22811 ⟨a22810, a22802, trivial⟩

theorem a22812 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0570.g22812 ⟨trivial, trivial, trivial⟩

theorem a22813 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22813 ⟨trivial, a22812, trivial⟩

theorem a22814 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0570.g22814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22815 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0570.g22815 ⟨a22814, a22813, trivial, trivial⟩

theorem a22816 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22817 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22817 ⟨trivial, a22816, trivial⟩

theorem a22818 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0570.g22818 ⟨trivial, a22817, trivial, trivial, trivial⟩

theorem a22819 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22820 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0570.g22820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22821 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0570.g22821 ⟨a22820, trivial, trivial, a22819, trivial⟩

theorem a22822 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22822 ⟨trivial, a22821, trivial⟩

theorem a22823 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0570.g22823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22824 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0570.g22824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22825 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22825 ⟨trivial, a22824, trivial⟩

theorem a22826 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0570.g22826 ⟨trivial, a22825, trivial, trivial, trivial, trivial, a22823, trivial⟩

theorem a22827 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0570.g22827 ⟨a22826, a22822, a22818, trivial⟩

theorem a22828 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22828 ⟨trivial, a22827, trivial⟩

theorem a22829 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0570.g22829 ⟨trivial, trivial, trivial, trivial⟩

theorem a22830 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0570.g22830 ⟨a22829, a22828, a22815, trivial⟩

theorem a22831 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0570.g22831 ⟨trivial, trivial, trivial, trivial⟩

theorem a22832 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0570.g22832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22833 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0570.g22833 ⟨a22832, trivial, a22831, trivial⟩

theorem a22834 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22835 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0570.g22835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22836 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0570.g22836 ⟨trivial, a22835, trivial⟩

theorem a22837 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0570.g22837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22838 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0570.g22838 ⟨a22837, a22836, trivial, trivial, trivial, trivial, a22834, trivial⟩

theorem a22839 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0570.g22839 ⟨a22838, a22833, trivial⟩

theorem a22840 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22840 ⟨trivial, a22839, trivial⟩

theorem a22841 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0571.g22841 ⟨trivial, trivial, trivial, trivial⟩

theorem a22842 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0571.g22842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22843 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0571.g22843 ⟨trivial, trivial, a22842, trivial⟩

theorem a22844 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22844 ⟨trivial, a22843, trivial⟩

theorem a22845 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0571.g22845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22846 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0571.g22846 ⟨a22845, a22844, a22841, trivial⟩

theorem a22847 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0571.g22847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22848 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0571.g22848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22849 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0571.g22849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22850 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0571.g22850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22851 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22851 ⟨trivial, a22850, trivial⟩

theorem a22852 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0571.g22852 ⟨trivial, a22851, trivial, a22849, trivial⟩

theorem a22853 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22853 ⟨trivial, a22852, trivial⟩

theorem a22854 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0571.g22854 ⟨trivial, a22853, a22848, trivial⟩

theorem a22855 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0571.g22855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22856 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0571.g22856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22857 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22857 ⟨trivial, a22856, trivial⟩

theorem a22858 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0571.g22858 ⟨trivial, a22857, a22855, trivial⟩

theorem a22859 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22859 ⟨trivial, a22858, trivial⟩

theorem a22860 : GoodAt (mkPar 10 4) tab10 [3, 5, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0571.g22860 ⟨trivial, trivial, trivial⟩

theorem a22861 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0571.g22861 ⟨trivial, a22860, trivial, trivial, trivial, trivial⟩

theorem a22862 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0571.g22862 ⟨a22861, a22859, a22854, a22847, trivial, a22846, trivial⟩

theorem a22863 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0571.g22863 ⟨a22862, a22840, a22830, trivial, a22811, trivial⟩

theorem a22864 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0571.g22864 ⟨a22863, a22797, trivial⟩

theorem a22865 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0571.g22865 ⟨trivial, trivial, trivial⟩

theorem a22866 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0571.g22866 ⟨a22865, trivial⟩

theorem a22867 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0571.g22867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22868 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0571.g22868 ⟨a22867, trivial, trivial⟩

theorem a22869 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0571.g22869 ⟨trivial, trivial, trivial, trivial⟩

theorem a22870 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22870 ⟨trivial, a22869, trivial⟩

theorem a22871 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0571.g22871 ⟨trivial, a22870, trivial⟩

theorem a22872 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0571.g22872 ⟨trivial, trivial, trivial⟩

theorem a22873 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0571.g22873 ⟨a22872, trivial⟩

theorem a22874 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0571.g22874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22875 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0571.g22875 ⟨a22874, a22873, a22871, trivial, a22868, trivial⟩

theorem a22876 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0571.g22876 ⟨a22875, a22866, trivial⟩

theorem a22877 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0571.g22877 ⟨trivial, trivial, trivial⟩

theorem a22878 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0571.g22878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22879 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0571.g22879 ⟨a22878, a22877, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
