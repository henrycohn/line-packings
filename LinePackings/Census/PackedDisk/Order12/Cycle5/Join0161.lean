module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0644
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0645
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0646
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0647
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0160

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25760 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0644.g25760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0644.g25761 ⟨a25760, a25759, trivial, trivial⟩

theorem a25762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0644.g25762 ⟨a25761, trivial, trivial⟩

theorem a25763 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25763 ⟨trivial, trivial, trivial, trivial⟩

theorem a25764 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25764 ⟨trivial, a25763, trivial⟩

theorem a25765 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0644.g25765 ⟨trivial, a25764, trivial, trivial, trivial, trivial⟩

theorem a25766 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0644.g25766 ⟨a25765, a25762, trivial⟩

theorem a25767 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0644.g25767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0644.g25768 ⟨a25767, trivial, trivial, trivial, trivial, trivial⟩

theorem a25769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0644.g25769 ⟨a25768, trivial, trivial⟩

theorem a25770 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0644.g25770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0644.g25771 ⟨a25770, a25769, trivial⟩

theorem a25772 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25772 ⟨trivial, a25771, trivial⟩

theorem a25773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25773 ⟨trivial, trivial, trivial, trivial⟩

theorem a25774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0644.g25774 ⟨trivial, trivial, trivial⟩

theorem a25775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25775 ⟨trivial, a25774, trivial⟩

theorem a25776 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0644.g25776 ⟨trivial, a25775, trivial, trivial⟩

theorem a25777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25777 ⟨trivial, trivial, trivial, trivial⟩

theorem a25778 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25778 ⟨trivial, a25777, trivial⟩

theorem a25779 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0644.g25779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25780 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0644.g25780 ⟨a25779, a25778, a25776, trivial⟩

theorem a25781 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25781 ⟨trivial, a25780, trivial⟩

theorem a25782 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0644.g25782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25783 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25783 ⟨trivial, a25782, trivial⟩

theorem a25784 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0644.g25784 ⟨trivial, a25783, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25785 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0644.g25785 ⟨a25784, a25781, trivial, trivial, trivial, a25773, trivial⟩

theorem a25786 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0644.g25786 ⟨a25785, a25772, a25766, trivial⟩

theorem a25787 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25787 ⟨trivial, trivial, trivial, trivial⟩

theorem a25788 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25788 ⟨trivial, a25787, trivial⟩

theorem a25789 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0644.g25789 ⟨a25788, trivial⟩

theorem a25790 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25790 ⟨trivial, trivial, trivial, trivial⟩

theorem a25791 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0644.g25791 ⟨trivial, trivial, trivial, trivial⟩

theorem a25792 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0644.g25792 ⟨trivial, a25791, trivial⟩

theorem a25793 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0644.g25793 ⟨trivial, a25792, a25790, trivial⟩

theorem a25794 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0644.g25794 ⟨a25793, a25789, a25786, trivial⟩

theorem a25795 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0644.g25795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25796 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0644.g25796 ⟨a25795, trivial, trivial⟩

theorem a25797 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0644.g25797 ⟨trivial, trivial, a25796, trivial⟩

theorem a25798 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0644.g25798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25799 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0644.g25799 ⟨a25798, trivial, trivial⟩

theorem a25800 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25800 ⟨trivial, a25799, trivial⟩

theorem a25801 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0645.g25801 ⟨trivial, a25800, a25797, trivial, trivial⟩

theorem a25802 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0645.g25802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25803 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25803 ⟨trivial, a25802, trivial⟩

theorem a25804 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0645.g25804 ⟨trivial, a25803, trivial, trivial, trivial, trivial, trivial⟩

theorem a25805 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0645.g25805 ⟨a25804, trivial, trivial, trivial, trivial⟩

theorem a25806 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0645.g25806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25807 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0645.g25807 ⟨a25806, trivial, a25805, trivial⟩

theorem a25808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0645.g25808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25809 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0645.g25809 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25810 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0645.g25810 ⟨trivial, trivial, a25809, trivial⟩

theorem a25811 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25811 ⟨trivial, a25810, trivial⟩

theorem a25812 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0645.g25812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25813 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0645.g25813 ⟨a25812, a25811, trivial, trivial, trivial, a25808, trivial⟩

theorem a25814 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0645.g25814 ⟨a25813, a25807, trivial⟩

theorem a25815 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25815 ⟨trivial, a25814, trivial⟩

theorem a25816 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0645.g25816 ⟨trivial, trivial, trivial⟩

theorem a25817 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0645.g25817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25818 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0645.g25818 ⟨trivial, trivial, trivial, trivial⟩

theorem a25819 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0645.g25819 ⟨a25818, trivial⟩

theorem a25820 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0645.g25820 ⟨trivial, trivial, trivial, trivial⟩

theorem a25821 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0645.g25821 ⟨a25820, trivial⟩

theorem a25822 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0645.g25822 ⟨trivial, a25821, a25819, trivial, trivial⟩

theorem a25823 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0645.g25823 ⟨trivial, trivial, trivial, trivial⟩

theorem a25824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0645.g25824 ⟨trivial, trivial, trivial, trivial⟩

theorem a25825 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25825 ⟨trivial, a25824, trivial⟩

theorem a25826 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0645.g25826 ⟨trivial, a25825, a25823, trivial⟩

theorem a25827 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25827 ⟨trivial, a25826, trivial⟩

theorem a25828 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0645.g25828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25829 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0645.g25829 ⟨a25828, a25827, trivial, a25822, a25817, trivial, a25816, trivial⟩

theorem a25830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0645.g25830 ⟨a25829, a25815, a25801, trivial, trivial⟩

theorem a25831 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0645.g25831 ⟨a25830, trivial, trivial⟩

theorem a25832 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0645.g25832 ⟨trivial, trivial, trivial, trivial⟩

theorem a25833 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0645.g25833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0645.g25834 ⟨a25833, trivial, a25832, trivial⟩

theorem a25835 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0645.g25835 ⟨trivial, trivial, trivial⟩

theorem a25836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0645.g25836 ⟨trivial, a25835, trivial, trivial, trivial⟩

theorem a25837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0645.g25837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25838 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0645.g25838 ⟨a25837, a25836, trivial⟩

theorem a25839 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0645.g25839 ⟨trivial, a25838, trivial⟩

theorem a25840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25840 ⟨trivial, a25839, trivial⟩

theorem a25841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25841 ⟨trivial, a25840, trivial⟩

theorem a25842 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0646.g25842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25843 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0646.g25843 ⟨a25842, trivial, trivial, trivial, trivial⟩

theorem a25844 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0646.g25844 ⟨trivial, trivial, a25843, trivial⟩

theorem a25845 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0646.g25845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25846 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0646.g25846 ⟨a25845, a25844, trivial⟩

theorem a25847 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25847 ⟨trivial, a25846, trivial⟩

theorem a25848 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0646.g25848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0646.g25849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25850 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25850 ⟨trivial, a25849, trivial⟩

theorem a25851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0646.g25851 ⟨trivial, a25850, trivial, trivial⟩

theorem a25852 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25852 ⟨trivial, a25851, trivial⟩

theorem a25853 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25853 ⟨trivial, a25852, trivial⟩

theorem a25854 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25854 ⟨trivial, a25853, trivial⟩

theorem a25855 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0646.g25855 ⟨trivial, trivial, trivial⟩

theorem a25856 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25856 ⟨trivial, a25855, trivial⟩

theorem a25857 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25857 ⟨trivial, a25856, trivial⟩

theorem a25858 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0646.g25858 ⟨trivial, trivial, trivial, trivial⟩

theorem a25859 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25859 ⟨trivial, a25858, trivial⟩

theorem a25860 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0646.g25860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25861 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0646.g25861 ⟨a25860, a25859, a25857, a25854, trivial, trivial, trivial, trivial, a25848, trivial⟩

theorem a25862 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0646.g25862 ⟨a25861, a25847, a25841, trivial, trivial, a25834, trivial⟩

theorem a25863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0646.g25863 ⟨a25862, trivial, trivial⟩

theorem a25864 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25864 ⟨trivial, a25863, trivial⟩

theorem a25865 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0646.g25865 ⟨trivial, trivial, trivial⟩

theorem a25866 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25866 ⟨trivial, a25865, trivial⟩

theorem a25867 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0646.g25867 ⟨trivial, a25866, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25868 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0646.g25868 ⟨a25867, trivial, trivial⟩

theorem a25869 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0646.g25869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25870 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0646.g25870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25871 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0646.g25871 ⟨a25870, trivial, a25869, trivial⟩

theorem a25872 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0646.g25872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0646.g25873 ⟨a25872, a25871, trivial⟩

theorem a25874 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25874 ⟨trivial, a25873, trivial⟩

theorem a25875 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0646.g25875 ⟨trivial, trivial, trivial, trivial⟩

theorem a25876 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25876 ⟨trivial, a25875, trivial⟩

theorem a25877 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0646.g25877 ⟨trivial, a25876, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25878 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0646.g25878 ⟨a25877, a25874, trivial, trivial⟩

theorem a25879 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0646.g25879 ⟨trivial, a25878, trivial⟩

theorem a25880 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0647.g25880 ⟨trivial, trivial, trivial, trivial⟩

theorem a25881 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0647.g25881 ⟨trivial, trivial, trivial, trivial⟩

theorem a25882 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25882 ⟨trivial, a25881, trivial⟩

theorem a25883 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0647.g25883 ⟨trivial, a25882, trivial, trivial, trivial⟩

theorem a25884 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25884 ⟨trivial, a25883, trivial⟩

theorem a25885 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0647.g25885 ⟨trivial, a25884, trivial, trivial, trivial, trivial, a25880, trivial⟩

theorem a25886 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0647.g25886 ⟨a25885, a25879, trivial, trivial, trivial, a25868, trivial⟩

theorem a25887 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0647.g25887 ⟨a25886, a25864, a25831, trivial⟩

theorem a25888 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0647.g25888 ⟨trivial, trivial, trivial⟩

theorem a25889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0647.g25889 ⟨trivial, a25888, trivial, trivial, trivial, trivial⟩

theorem a25890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0647.g25890 ⟨a25889, trivial, trivial⟩

theorem a25891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25891 ⟨trivial, a25890, trivial⟩

theorem a25892 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0647.g25892 ⟨trivial, trivial, a25891, trivial⟩

theorem a25893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0647.g25893 ⟨trivial, trivial, trivial, trivial⟩

theorem a25894 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0647.g25894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0647.g25895 ⟨a25894, trivial, trivial, trivial⟩

theorem a25896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25896 ⟨trivial, a25895, trivial⟩

theorem a25897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0647.g25897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0647.g25898 ⟨a25897, a25896, a25893, trivial⟩

theorem a25899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0647.g25899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25900 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0647.g25900 ⟨trivial, trivial, trivial, trivial⟩

theorem a25901 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25901 ⟨trivial, a25900, trivial⟩

theorem a25902 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0647.g25902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25903 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0647.g25903 ⟨a25902, a25901, trivial, trivial, trivial, a25899, trivial⟩

theorem a25904 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0647.g25904 ⟨a25903, a25898, trivial⟩

theorem a25905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0647.g25905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25906 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25906 ⟨trivial, a25905, trivial⟩

theorem a25907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0647.g25907 ⟨trivial, trivial, trivial, trivial⟩

theorem a25908 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25908 ⟨trivial, a25907, trivial⟩

theorem a25909 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0647.g25909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0647.g25910 ⟨a25909, a25908, trivial, trivial, trivial⟩

theorem a25911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0647.g25911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25912 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0647.g25912 ⟨trivial, trivial, trivial, trivial, trivial, a25911, trivial⟩

theorem a25913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0647.g25913 ⟨a25912, a25910, trivial⟩

theorem a25914 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25914 ⟨trivial, a25913, trivial⟩

theorem a25915 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0647.g25915 ⟨trivial, a25914, a25906, trivial⟩

theorem a25916 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0647.g25916 ⟨trivial, trivial, trivial⟩

theorem a25917 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0647.g25917 ⟨trivial, a25916, trivial⟩

theorem a25918 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0647.g25918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25919 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0647.g25919 ⟨a25918, a25917, a25915, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
