module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0644
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0645
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0646
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0647
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0043
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0086
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0100
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0124
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0129
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0138
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0147
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0150
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0155
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0158
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0159
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0160

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a25760 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0644.g25760 ⟨trivial, a25759, trivial, trivial, trivial⟩

theorem a25761 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25762 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25762 ⟨trivial, a25761, trivial⟩

theorem a25763 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0644.g25763 ⟨trivial, a25762, trivial, trivial⟩

theorem a25764 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25765 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25765 ⟨trivial, a25764, trivial⟩

theorem a25766 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25767 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0644.g25767 ⟨a25766, a25765, a25763, a25760, trivial⟩

theorem a25768 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25768 ⟨trivial, a25767, trivial⟩

theorem a25769 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0644.g25769 ⟨trivial, a25768, a25758, trivial⟩

theorem a25770 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25771 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0644.g25771 ⟨trivial, trivial, trivial, a25770, trivial⟩

theorem a25772 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25772 ⟨trivial, trivial, trivial, trivial⟩

theorem a25773 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0644.g25773 ⟨trivial, trivial, a25772, trivial, trivial⟩

theorem a25774 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25775 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25776 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25776 ⟨trivial, a25775, trivial⟩

theorem a25777 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0644.g25777 ⟨trivial, a25776, a25774, trivial⟩

theorem a25778 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0644.g25778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25779 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0644.g25779 ⟨a25778, a25777, a25773, a25771, trivial⟩

theorem a25780 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25780 ⟨trivial, a25779, trivial⟩

theorem a25781 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25781 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25782 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25783 : GoodAt (mkPar 10 4) tab10 [1, 6, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0644.g25783 ⟨a25782, trivial⟩

theorem a25784 : GoodAt (mkPar 10 4) tab10 [6, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0644.g25784 ⟨a25783, trivial, trivial⟩

theorem a25785 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25786 : GoodAt (mkPar 10 4) tab10 [7, 5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0644.g25786 ⟨a25785, trivial⟩

theorem a25787 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0644.g25787 ⟨a25786, a25784, trivial, trivial, trivial, trivial, trivial, a25781, trivial⟩

theorem a25788 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0644.g25788 ⟨a25787, a25780, a25769, a25753, trivial, a25748, trivial⟩

theorem a25789 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0644.g25789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25790 : GoodAt (mkPar 10 4) tab10 [1, 5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0644.g25790 ⟨a25789, trivial⟩

theorem a25791 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0644.g25791 ⟨a25790, a25788, trivial⟩

theorem a25792 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25793 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25793 ⟨trivial, trivial, trivial, trivial⟩

theorem a25794 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25794 ⟨trivial, trivial, trivial, trivial⟩

theorem a25795 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0644.g25795 ⟨a25794, trivial⟩

theorem a25796 : GoodAt (mkPar 10 4) tab10 [0, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block0644.g25796 ⟨a25795, a25793, a25792, trivial, trivial, trivial, trivial⟩

theorem a25797 : GoodAt (mkPar 10 4) tab10 [0, 0, 8, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25798 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 8, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25799 : GoodAt (mkPar 10 4) tab10 [5, 0, 8, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0644.g25799 ⟨a25798, trivial⟩

theorem a25800 : GoodAt (mkPar 10 4) tab10 [0, 8, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0645.g25800 ⟨a25799, trivial, trivial, trivial, trivial, a25797, trivial⟩

theorem a25801 : GoodAt (mkPar 10 4) tab10 [8, 6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0645.g25801 ⟨a25800, trivial⟩

theorem a25802 : GoodAt (mkPar 10 4) tab10 [6, 0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block0645.g25802 ⟨a25801, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a25796, trivial⟩

theorem a25803 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0645.g25803 ⟨a25802, a25791, a25739, a25731, trivial, trivial, a25726, trivial⟩

theorem a25804 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25804 ⟨trivial, trivial, trivial, trivial⟩

theorem a25805 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0645.g25805 ⟨trivial, trivial, a25804, trivial, trivial⟩

theorem a25806 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25806 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25807 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25808 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0645.g25808 ⟨trivial, trivial, a25807, trivial⟩

theorem a25809 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25810 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0645.g25810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25811 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25811 ⟨trivial, a25810, trivial⟩

theorem a25812 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0645.g25812 ⟨trivial, a25811, trivial, trivial⟩

theorem a25813 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0645.g25813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25814 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0645.g25814 ⟨a25813, a25812, a25809, trivial, trivial, trivial⟩

theorem a25815 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25815 ⟨trivial, a25814, trivial⟩

theorem a25816 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0645.g25816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25817 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0645.g25817 ⟨a25816, a25815, a25808, a25806, a25805, trivial⟩

theorem a25818 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25818 ⟨trivial, trivial, trivial, trivial⟩

theorem a25819 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0645.g25819 ⟨trivial, trivial, a25818, trivial⟩

theorem a25820 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25820 ⟨trivial, trivial, trivial, trivial⟩

theorem a25821 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25821 ⟨trivial, a25820, trivial⟩

theorem a25822 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0645.g25822 ⟨trivial, a25821, a25819, trivial, trivial⟩

theorem a25823 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25824 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25824 ⟨trivial, trivial, trivial, trivial⟩

theorem a25825 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0645.g25825 ⟨trivial, trivial, a25824, a25823, trivial⟩

theorem a25826 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0645.g25826 ⟨trivial, trivial, a25825, trivial⟩

theorem a25827 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0645.g25827 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25828 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25829 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0645.g25829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25830 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0645.g25830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25831 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25831 ⟨trivial, a25830, trivial⟩

theorem a25832 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0645.g25832 ⟨trivial, a25831, a25829, trivial⟩

theorem a25833 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0645.g25833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25834 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0645.g25834 ⟨a25833, a25832, a25828, a25827, trivial, trivial⟩

theorem a25835 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25836 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25836 ⟨trivial, trivial, trivial, trivial⟩

theorem a25837 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block0645.g25837 ⟨trivial, trivial, a25836, trivial, trivial, trivial⟩

theorem a25838 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25838 ⟨trivial, trivial, trivial, trivial⟩

theorem a25839 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0645.g25839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25840 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25840 ⟨trivial, a25839, trivial⟩

theorem a25841 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block0646.g25841 ⟨trivial, a25840, a25838, trivial, trivial, trivial⟩

theorem a25842 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25842 ⟨trivial, a25841, trivial⟩

theorem a25843 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0646.g25843 ⟨trivial, a25842, a25837, trivial⟩

theorem a25844 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25845 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25845 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25846 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25846 ⟨trivial, a25845, trivial⟩

theorem a25847 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0646.g25847 ⟨trivial, a25846, trivial, trivial⟩

theorem a25848 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0646.g25848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25849 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0646.g25849 ⟨a25848, a25847, a25844, trivial, trivial, trivial⟩

theorem a25850 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25850 ⟨trivial, a25849, trivial⟩

theorem a25851 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25851 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25852 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0646.g25852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25851, trivial⟩

theorem a25853 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0646.g25853 ⟨a25852, a25850, a25843, a25835, a25834, trivial⟩

theorem a25854 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25854 ⟨trivial, a25853, trivial⟩

theorem a25855 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25856 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25856 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25857 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25857 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25858 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25858 ⟨a25857, trivial⟩

theorem a25859 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0646.g25859 ⟨a25858, trivial, trivial, trivial, a25856, trivial⟩

theorem a25860 : GoodAt (mkPar 10 4) tab10 [7, 5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25860 ⟨a25859, trivial⟩

theorem a25861 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0646.g25861 ⟨a25860, trivial, trivial, trivial, trivial, trivial, trivial, a25855, trivial⟩

theorem a25862 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0646.g25862 ⟨a25861, a25854, a25826, a25822, trivial, a25817, trivial⟩

theorem a25863 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25863 ⟨a25862, trivial⟩

theorem a25864 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 0, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0646.g25864 ⟨trivial, trivial, trivial⟩

theorem a25865 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0646.g25865 ⟨a25864, trivial, trivial, trivial, trivial⟩

theorem a25866 : GoodAt (mkPar 10 4) tab10 [5, 0, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25866 ⟨a25865, trivial⟩

theorem a25867 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0646.g25867 ⟨a25866, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25868 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25868 ⟨trivial, trivial, trivial, trivial⟩

theorem a25869 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25870 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25870 ⟨trivial, a25869, trivial⟩

theorem a25871 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25872 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25872 ⟨trivial, trivial, trivial, trivial⟩

theorem a25873 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25874 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25875 : GoodAt (mkPar 10 4) tab10 [1, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25875 ⟨a25874, trivial⟩

theorem a25876 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0646.g25876 ⟨a25875, a25873, trivial⟩

theorem a25877 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25878 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0646.g25878 ⟨a25877, trivial⟩

theorem a25879 : GoodAt (mkPar 10 4) tab10 [0, 6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0646.g25879 ⟨a25878, a25876, a25872, trivial, trivial, a25871, trivial⟩

theorem a25880 : GoodAt (mkPar 10 4) tab10 [6, 0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0647.g25880 ⟨a25879, trivial⟩

theorem a25881 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0647.g25881 ⟨a25880, a25870, a25868, trivial, trivial, trivial, a25867, trivial⟩

theorem a25882 : GoodAt (mkPar 10 4) tab10 [5, 5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0647.g25882 ⟨a25881, trivial⟩

theorem a25883 : GoodAt (mkPar 10 4) tab10 [5, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0647.g25883 ⟨a25882, a25863, trivial, trivial, trivial, a25803, trivial⟩

theorem a25884 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0647.g25884 ⟨a25883, a25693, a25440, trivial, trivial, a25305, trivial⟩

theorem a25885 : GoodAt (mkPar 10 4) tab10 [5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0647.g25885 ⟨a25884, a24849, a24138, trivial, trivial, a23606, trivial⟩

theorem a25886 : GoodAt (mkPar 10 4) tab10 [4, 1] :=
  good_split _ _ 300 _ 6 4 Block0647.g25886 ⟨a25885, a22221, a20674, trivial, a19921, a19919, trivial⟩

theorem a25887 : GoodAt (mkPar 10 4) tab10 [1] :=
  good_split _ _ 300 _ 5 0 Block0647.g25887 ⟨a25886, a16153, a13804, a13800, a13797, trivial⟩

theorem a25888 : GoodAt (mkPar 10 4) tab10 [] :=
  good_split _ _ 300 _ 2 0 Block0647.g25888 ⟨a25887, a7031, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 10 4) tab10 (root (mkPar 10 4)) :=
  good_root _ _ a25888

end LinePackings.Census.PackedDisk.Order10.Cycle4
