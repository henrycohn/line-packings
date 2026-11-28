module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0644
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0645
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0646
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0647
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0160

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a25760 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0644.g25760 ⟨a25759, a25757, trivial⟩

theorem a25761 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25761 ⟨trivial, trivial, trivial, trivial⟩

theorem a25762 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0644.g25762 ⟨a25761, trivial, a25760, trivial⟩

theorem a25763 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25763 ⟨trivial, trivial, trivial, trivial⟩

theorem a25764 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25765 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25765 ⟨trivial, a25764, trivial⟩

theorem a25766 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25766 ⟨trivial, a25765, trivial⟩

theorem a25767 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0644.g25767 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25768 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0644.g25768 ⟨a25767, trivial, trivial, trivial, a25766, trivial⟩

theorem a25769 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0644.g25769 ⟨a25768, trivial, a25763, trivial⟩

theorem a25770 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0644.g25770 ⟨trivial, trivial, trivial⟩

theorem a25771 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25771 ⟨trivial, a25770, trivial⟩

theorem a25772 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25772 ⟨trivial, a25771, trivial⟩

theorem a25773 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0644.g25773 ⟨trivial, trivial, trivial⟩

theorem a25774 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0644.g25774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25775 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0644.g25775 ⟨trivial, trivial, a25774, trivial⟩

theorem a25776 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25776 ⟨trivial, a25775, trivial⟩

theorem a25777 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0644.g25777 ⟨trivial, a25776, a25773, trivial⟩

theorem a25778 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25779 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0644.g25779 ⟨a25778, trivial, trivial, trivial, trivial⟩

theorem a25780 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25780 ⟨trivial, a25779, trivial⟩

theorem a25781 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25781 ⟨trivial, a25780, trivial⟩

theorem a25782 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0644.g25782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25783 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0644.g25783 ⟨trivial, trivial, trivial, trivial, trivial, a25782, trivial⟩

theorem a25784 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0644.g25784 ⟨trivial, trivial, a25783, trivial⟩

theorem a25785 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25785 ⟨trivial, trivial, trivial, trivial⟩

theorem a25786 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0644.g25786 ⟨trivial, trivial, trivial, trivial⟩

theorem a25787 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25787 ⟨trivial, a25786, trivial⟩

theorem a25788 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25789 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0644.g25789 ⟨a25788, a25787, a25785, trivial, trivial, trivial, a25784, trivial⟩

theorem a25790 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0644.g25790 ⟨a25789, a25781, a25777, trivial, trivial, trivial, trivial⟩

theorem a25791 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0644.g25791 ⟨a25790, a25772, a25769, trivial, trivial⟩

theorem a25792 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25793 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0644.g25793 ⟨a25792, trivial, trivial, trivial⟩

theorem a25794 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25795 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25795 ⟨trivial, a25794, trivial⟩

theorem a25796 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0644.g25796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25797 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0644.g25797 ⟨trivial, trivial, a25796, trivial⟩

theorem a25798 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0644.g25798 ⟨trivial, a25797, trivial⟩

theorem a25799 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0644.g25799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25800 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0645.g25800 ⟨a25799, a25798, trivial, trivial, trivial, trivial, trivial, a25795, trivial⟩

theorem a25801 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0645.g25801 ⟨a25800, trivial, a25793, trivial, trivial⟩

theorem a25802 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25802 ⟨trivial, trivial, trivial, trivial⟩

theorem a25803 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0645.g25803 ⟨trivial, trivial, trivial⟩

theorem a25804 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25804 ⟨trivial, a25803, trivial⟩

theorem a25805 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0645.g25805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25806 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0645.g25806 ⟨a25805, a25804, trivial, trivial, trivial⟩

theorem a25807 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25807 ⟨trivial, a25806, trivial⟩

theorem a25808 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25808 ⟨trivial, a25807, trivial⟩

theorem a25809 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25810 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25810 ⟨trivial, a25809, trivial⟩

theorem a25811 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25811 ⟨trivial, a25810, trivial⟩

theorem a25812 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0645.g25812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25813 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25813 ⟨trivial, a25812, trivial⟩

theorem a25814 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0645.g25814 ⟨trivial, trivial, trivial, trivial⟩

theorem a25815 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25815 ⟨trivial, a25814, trivial⟩

theorem a25816 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0645.g25816 ⟨trivial, a25815, trivial, trivial, trivial, trivial, trivial, a25813, trivial⟩

theorem a25817 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0645.g25817 ⟨a25816, a25811, trivial, trivial, trivial, trivial⟩

theorem a25818 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25818 ⟨trivial, a25817, trivial⟩

theorem a25819 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0645.g25819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25820 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25820 ⟨trivial, a25819, trivial⟩

theorem a25821 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25821 ⟨trivial, a25820, trivial⟩

theorem a25822 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0645.g25822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25823 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0645.g25823 ⟨a25822, a25821, trivial, trivial, trivial, trivial⟩

theorem a25824 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0645.g25824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25825 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25825 ⟨trivial, a25824, trivial⟩

theorem a25826 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0645.g25826 ⟨trivial, a25825, trivial, trivial⟩

theorem a25827 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0645.g25827 ⟨trivial, trivial, trivial⟩

theorem a25828 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25828 ⟨trivial, a25827, trivial⟩

theorem a25829 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0645.g25829 ⟨trivial, a25828, trivial, trivial, trivial, trivial, trivial⟩

theorem a25830 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25830 ⟨trivial, a25829, trivial⟩

theorem a25831 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0645.g25831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25832 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 30 Block0645.g25832 ⟨a25831, a25830, a25826, trivial, trivial, trivial, trivial, a25823, trivial⟩

theorem a25833 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0645.g25833 ⟨a25832, a25818, a25808, a25802, trivial, a25801, trivial⟩

theorem a25834 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0645.g25834 ⟨a25833, a25791, trivial⟩

theorem a25835 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0645.g25835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25836 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0645.g25836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25837 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0645.g25837 ⟨a25836, a25835, trivial⟩

theorem a25838 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0645.g25838 ⟨trivial, a25837, trivial⟩

theorem a25839 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0645.g25839 ⟨a25838, a25834, trivial⟩

theorem a25840 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25841 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0646.g25841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25842 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0646.g25842 ⟨a25841, trivial, a25840, trivial⟩

theorem a25843 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0646.g25843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25844 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0646.g25844 ⟨a25843, trivial, a25842, trivial, trivial⟩

theorem a25845 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25846 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25847 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25848 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25848 ⟨trivial, a25847, trivial⟩

theorem a25849 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0646.g25849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25850 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0646.g25850 ⟨a25849, a25848, a25846, trivial, trivial, trivial, a25845, trivial⟩

theorem a25851 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0646.g25851 ⟨a25850, a25844, trivial⟩

theorem a25852 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25852 ⟨trivial, trivial, trivial, trivial⟩

theorem a25853 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0646.g25853 ⟨trivial, trivial, a25852, trivial⟩

theorem a25854 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25854 ⟨trivial, trivial, trivial, trivial⟩

theorem a25855 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25855 ⟨trivial, trivial, trivial, trivial⟩

theorem a25856 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0646.g25856 ⟨trivial, trivial, a25855, trivial⟩

theorem a25857 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0646.g25857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25858 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0646.g25858 ⟨a25857, trivial, trivial, trivial⟩

theorem a25859 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25860 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25860 ⟨trivial, a25859, trivial⟩

theorem a25861 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25861 ⟨trivial, a25860, trivial⟩

theorem a25862 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0646.g25862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25863 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0646.g25863 ⟨a25862, a25861, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25864 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0646.g25864 ⟨a25863, trivial, a25858, trivial, trivial⟩

theorem a25865 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0646.g25865 ⟨trivial, trivial, trivial, trivial⟩

theorem a25866 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25867 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25867 ⟨trivial, a25866, trivial⟩

theorem a25868 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0646.g25868 ⟨trivial, trivial, trivial⟩

theorem a25869 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25869 ⟨trivial, a25868, trivial⟩

theorem a25870 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0646.g25870 ⟨trivial, a25869, trivial, trivial, trivial, trivial, trivial, a25867, trivial⟩

theorem a25871 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0646.g25871 ⟨a25870, trivial, a25865, trivial, trivial⟩

theorem a25872 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25872 ⟨trivial, a25871, trivial⟩

theorem a25873 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0646.g25873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25874 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0646.g25874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25875 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25875 ⟨trivial, a25874, trivial⟩

theorem a25876 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0646.g25876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25877 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0646.g25877 ⟨a25876, a25875, trivial, trivial, trivial, trivial, a25873, trivial⟩

theorem a25878 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0646.g25878 ⟨a25877, a25872, a25864, trivial⟩

theorem a25879 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0646.g25879 ⟨trivial, a25878, trivial⟩

theorem a25880 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0647.g25880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25881 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0647.g25881 ⟨trivial, trivial, a25880, trivial⟩

theorem a25882 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0647.g25882 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25883 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0647.g25883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25884 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25884 ⟨trivial, a25883, trivial⟩

theorem a25885 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0647.g25885 ⟨trivial, a25884, trivial, a25882, trivial⟩

theorem a25886 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25886 ⟨trivial, a25885, trivial⟩

theorem a25887 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0647.g25887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25888 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0647.g25888 ⟨a25887, a25886, trivial, trivial, trivial, trivial, trivial, a25881, trivial⟩

theorem a25889 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0647.g25889 ⟨a25888, a25879, a25856, a25854, a25853, trivial, a25851, trivial⟩

theorem a25890 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0647.g25890 ⟨a25889, a25839, a25762, trivial, trivial⟩

theorem a25891 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0647.g25891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25892 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0647.g25892 ⟨a25891, trivial, trivial, trivial, trivial⟩

theorem a25893 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0647.g25893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25894 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0647.g25894 ⟨a25893, a25892, trivial⟩

theorem a25895 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25895 ⟨trivial, a25894, trivial⟩

theorem a25896 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0647.g25896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25897 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0647.g25897 ⟨a25896, a25895, trivial, trivial, trivial⟩

theorem a25898 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25898 ⟨trivial, a25897, trivial⟩

theorem a25899 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0647.g25899 ⟨a25898, a25890, trivial⟩

theorem a25900 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0647.g25900 ⟨trivial, trivial, trivial, trivial⟩

theorem a25901 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25901 ⟨trivial, a25900, trivial⟩

theorem a25902 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0647.g25902 ⟨trivial, trivial, a25901, trivial⟩

theorem a25903 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0647.g25903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25904 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0647.g25904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25905 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0647.g25905 ⟨a25904, trivial, a25903, trivial⟩

theorem a25906 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0647.g25906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25907 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25907 ⟨trivial, a25906, trivial⟩

theorem a25908 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25908 ⟨trivial, a25907, trivial⟩

theorem a25909 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25909 ⟨trivial, a25908, trivial⟩

theorem a25910 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0647.g25910 ⟨trivial, trivial, trivial, trivial⟩

theorem a25911 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25911 ⟨trivial, a25910, trivial⟩

theorem a25912 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0647.g25912 ⟨trivial, a25911, trivial, trivial⟩

theorem a25913 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0647.g25913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25914 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 47 Block0647.g25914 ⟨a25913, trivial, a25912, trivial, trivial, trivial, trivial, trivial⟩

theorem a25915 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0647.g25915 ⟨a25914, a25909, a25905, trivial, trivial⟩

theorem a25916 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0647.g25916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25917 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0647.g25917 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25918 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0647.g25918 ⟨trivial, a25917, trivial⟩

theorem a25919 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0647.g25919 ⟨trivial, a25918, trivial, trivial, trivial, a25916, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
