module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0568
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0569
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0570
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0571
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0141

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a22720 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0568.g22720 ⟨trivial, a22719, trivial, trivial, trivial, a22717, trivial⟩

theorem a22721 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0568.g22721 ⟨a22720, a22716, a22713, trivial⟩

theorem a22722 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22722 ⟨trivial, a22721, trivial⟩

theorem a22723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22724 ⟨trivial, a22723, trivial⟩

theorem a22725 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22726 ⟨trivial, a22725, trivial⟩

theorem a22727 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22727 ⟨trivial, a22726, trivial⟩

theorem a22728 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0568.g22728 ⟨trivial, a22727, trivial, a22724, trivial⟩

theorem a22729 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22730 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22730 ⟨trivial, a22729, trivial⟩

theorem a22731 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0568.g22731 ⟨trivial, a22730, trivial, trivial, a22728, trivial⟩

theorem a22732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22733 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0568.g22733 ⟨a22732, trivial⟩

theorem a22734 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22734 ⟨trivial, a22733, trivial⟩

theorem a22735 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22735 ⟨trivial, a22734, trivial⟩

theorem a22736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22737 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0568.g22737 ⟨trivial, trivial, a22736, trivial⟩

theorem a22738 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22738 ⟨trivial, a22737, trivial⟩

theorem a22739 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22739 ⟨trivial, a22738, trivial⟩

theorem a22740 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0568.g22740 ⟨trivial, trivial, trivial, trivial⟩

theorem a22741 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0568.g22741 ⟨trivial, trivial, trivial, trivial⟩

theorem a22742 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22742 ⟨trivial, a22741, trivial⟩

theorem a22743 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0568.g22743 ⟨trivial, a22742, trivial, a22740, trivial⟩

theorem a22744 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22744 ⟨trivial, a22743, trivial⟩

theorem a22745 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0568.g22745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22746 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0568.g22746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a22745, trivial⟩

theorem a22747 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0568.g22747 ⟨a22746, a22744, a22739, a22735, trivial, trivial, trivial, a22731, trivial⟩

theorem a22748 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0568.g22748 ⟨a22747, a22722, a22708, a22700, trivial, trivial, trivial, a22689, trivial⟩

theorem a22749 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0568.g22749 ⟨a22748, a22666, a22635, trivial, trivial, a22616, trivial⟩

theorem a22750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0568.g22750 ⟨a22749, trivial, trivial⟩

theorem a22751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0568.g22751 ⟨trivial, trivial, trivial, trivial⟩

theorem a22752 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0568.g22752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22753 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0568.g22753 ⟨a22752, trivial, trivial, trivial, trivial, a22751, trivial⟩

theorem a22754 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0568.g22754 ⟨a22753, trivial, trivial⟩

theorem a22755 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22755 ⟨trivial, a22754, trivial⟩

theorem a22756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0568.g22756 ⟨a22755, a22750, trivial⟩

theorem a22757 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0568.g22757 ⟨trivial, trivial, trivial, trivial⟩

theorem a22758 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0568.g22758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22759 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0568.g22759 ⟨trivial, a22758, trivial⟩

theorem a22760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0569.g22760 ⟨trivial, a22759, trivial, trivial, trivial, a22757, trivial⟩

theorem a22761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0569.g22761 ⟨a22760, trivial, trivial⟩

theorem a22762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22762 ⟨trivial, a22761, trivial⟩

theorem a22763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0569.g22763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0569.g22764 ⟨a22763, a22762, trivial⟩

theorem a22765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0569.g22765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0569.g22766 ⟨a22765, trivial, a22764, trivial⟩

theorem a22767 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0569.g22767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22768 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0569.g22768 ⟨trivial, trivial, a22767, trivial⟩

theorem a22769 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22769 ⟨trivial, a22768, trivial⟩

theorem a22770 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0569.g22770 ⟨trivial, trivial, trivial⟩

theorem a22771 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0569.g22771 ⟨trivial, trivial, trivial⟩

theorem a22772 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22772 ⟨trivial, a22771, trivial⟩

theorem a22773 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0569.g22773 ⟨trivial, a22772, trivial, a22770, trivial⟩

theorem a22774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0569.g22774 ⟨trivial, trivial, trivial, trivial⟩

theorem a22775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22775 ⟨trivial, a22774, trivial⟩

theorem a22776 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0569.g22776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22777 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0569.g22777 ⟨a22776, a22775, trivial, trivial⟩

theorem a22778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22778 ⟨trivial, a22777, trivial⟩

theorem a22779 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22779 ⟨trivial, a22778, trivial⟩

theorem a22780 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0569.g22780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22781 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0569.g22781 ⟨a22780, a22779, trivial⟩

theorem a22782 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22782 ⟨trivial, a22781, trivial⟩

theorem a22783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0569.g22783 ⟨trivial, trivial, trivial, trivial⟩

theorem a22784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22784 ⟨trivial, a22783, trivial⟩

theorem a22785 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0569.g22785 ⟨trivial, trivial, a22784, trivial⟩

theorem a22786 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0569.g22786 ⟨trivial, trivial, trivial, a22785, trivial⟩

theorem a22787 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0569.g22787 ⟨trivial, trivial, trivial, trivial⟩

theorem a22788 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22788 ⟨trivial, a22787, trivial⟩

theorem a22789 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0569.g22789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0569.g22790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22791 ⟨trivial, a22790, trivial⟩

theorem a22792 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22792 ⟨trivial, a22791, trivial⟩

theorem a22793 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0569.g22793 ⟨trivial, trivial, a22792, trivial⟩

theorem a22794 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0569.g22794 ⟨trivial, a22793, trivial⟩

theorem a22795 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0569.g22795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22796 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 174 Block0569.g22796 ⟨a22795, a22794, trivial, a22789, trivial, a22788, trivial, trivial, trivial, a22786, trivial⟩

theorem a22797 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0569.g22797 ⟨a22796, a22782, a22773, a22769, trivial, trivial, a22766, trivial⟩

theorem a22798 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0569.g22798 ⟨a22797, trivial, trivial⟩

theorem a22799 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0569.g22799 ⟨trivial, trivial, trivial⟩

theorem a22800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0570.g22800 ⟨trivial, trivial, trivial⟩

theorem a22801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0570.g22801 ⟨trivial, trivial, trivial, trivial, a22800, trivial⟩

theorem a22802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0570.g22802 ⟨a22801, trivial, trivial⟩

theorem a22803 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0570.g22803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22804 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0570.g22804 ⟨a22803, trivial, trivial, trivial⟩

theorem a22805 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0570.g22805 ⟨a22804, a22802, trivial⟩

theorem a22806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0570.g22806 ⟨trivial, trivial, trivial, trivial⟩

theorem a22807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22807 ⟨trivial, a22806, trivial⟩

theorem a22808 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0570.g22808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0570.g22809 ⟨a22808, trivial, trivial, a22807, trivial⟩

theorem a22810 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0570.g22810 ⟨a22809, a22805, trivial⟩

theorem a22811 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0570.g22811 ⟨trivial, trivial, trivial⟩

theorem a22812 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0570.g22812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0570.g22813 ⟨a22812, trivial, a22811, trivial⟩

theorem a22814 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0570.g22814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22815 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0570.g22815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a22814, trivial⟩

theorem a22816 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0570.g22816 ⟨a22815, trivial, trivial, trivial, a22813, trivial⟩

theorem a22817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0570.g22817 ⟨a22816, a22810, trivial⟩

theorem a22818 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22818 ⟨trivial, a22817, trivial⟩

theorem a22819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0570.g22819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0570.g22820 ⟨a22819, trivial, trivial⟩

theorem a22821 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22821 ⟨trivial, a22820, trivial⟩

theorem a22822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0570.g22822 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0570.g22823 ⟨a22822, a22821, trivial⟩

theorem a22824 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0570.g22824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22825 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0570.g22825 ⟨a22824, trivial, a22823, trivial⟩

theorem a22826 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0570.g22826 ⟨trivial, trivial, trivial, trivial⟩

theorem a22827 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0570.g22827 ⟨trivial, trivial, trivial⟩

theorem a22828 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0570.g22828 ⟨trivial, a22827, a22826, trivial⟩

theorem a22829 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22829 ⟨trivial, a22828, trivial⟩

theorem a22830 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0570.g22830 ⟨trivial, trivial, trivial, trivial⟩

theorem a22831 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0570.g22831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0570.g22832 ⟨a22831, trivial, trivial, trivial⟩

theorem a22833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22833 ⟨trivial, a22832, trivial⟩

theorem a22834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0570.g22834 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22835 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0570.g22835 ⟨a22834, a22833, trivial⟩

theorem a22836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0570.g22836 ⟨trivial, trivial, trivial⟩

theorem a22837 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0570.g22837 ⟨trivial, a22836, trivial⟩

theorem a22838 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0570.g22838 ⟨trivial, trivial, trivial, trivial⟩

theorem a22839 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0570.g22839 ⟨trivial, trivial, trivial, trivial, trivial, a22838, trivial⟩

theorem a22840 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0571.g22840 ⟨a22839, a22837, a22835, trivial⟩

theorem a22841 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22841 ⟨trivial, a22840, trivial⟩

theorem a22842 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22842 ⟨trivial, trivial, trivial, trivial⟩

theorem a22843 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0571.g22843 ⟨trivial, trivial, trivial, a22842, trivial⟩

theorem a22844 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22844 ⟨trivial, trivial, trivial, trivial⟩

theorem a22845 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22845 ⟨trivial, a22844, trivial⟩

theorem a22846 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22846 ⟨trivial, trivial, trivial, trivial⟩

theorem a22847 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0571.g22847 ⟨trivial, trivial, trivial, a22846, trivial⟩

theorem a22848 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22848 ⟨trivial, a22847, trivial⟩

theorem a22849 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0571.g22849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22850 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0571.g22850 ⟨a22849, a22848, trivial, trivial, a22845, trivial, trivial, trivial, a22843, trivial⟩

theorem a22851 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0571.g22851 ⟨a22850, a22841, a22830, a22829, trivial, trivial, a22825, trivial⟩

theorem a22852 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0571.g22852 ⟨a22851, a22818, trivial, trivial⟩

theorem a22853 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22853 ⟨trivial, trivial, trivial, trivial⟩

theorem a22854 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22854 ⟨trivial, a22853, trivial⟩

theorem a22855 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0571.g22855 ⟨a22854, a22852, trivial⟩

theorem a22856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0571.g22856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0571.g22857 ⟨a22856, trivial, trivial⟩

theorem a22858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22858 ⟨trivial, a22857, trivial⟩

theorem a22859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22859 ⟨trivial, a22858, trivial⟩

theorem a22860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22860 ⟨trivial, a22859, trivial⟩

theorem a22861 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22861 ⟨trivial, a22860, trivial⟩

theorem a22862 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22862 ⟨trivial, trivial, trivial, trivial⟩

theorem a22863 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22863 ⟨trivial, a22862, trivial⟩

theorem a22864 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0571.g22864 ⟨trivial, a22863, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22865 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0571.g22865 ⟨a22864, a22861, trivial, trivial⟩

theorem a22866 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0571.g22866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0571.g22867 ⟨a22866, trivial, trivial, trivial⟩

theorem a22868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22868 ⟨trivial, a22867, trivial⟩

theorem a22869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0571.g22869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22870 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0571.g22870 ⟨a22869, a22868, trivial⟩

theorem a22871 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22871 ⟨trivial, trivial, trivial, trivial⟩

theorem a22872 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0571.g22872 ⟨trivial, trivial, trivial, trivial, trivial, a22871, trivial⟩

theorem a22873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0571.g22873 ⟨a22872, trivial, a22870, trivial⟩

theorem a22874 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22874 ⟨trivial, a22873, trivial⟩

theorem a22875 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0571.g22875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22876 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0571.g22876 ⟨trivial, trivial, trivial, trivial⟩

theorem a22877 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0571.g22877 ⟨trivial, trivial, trivial, a22876, trivial⟩

theorem a22878 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0571.g22878 ⟨trivial, a22877, trivial⟩

theorem a22879 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0571.g22879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
