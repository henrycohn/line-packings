module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0744
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0745
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0746
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0747
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0185

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a29760 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0744.g29760 ⟨a29759, a29758, a29756, trivial⟩

theorem a29761 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29761 ⟨trivial, a29760, trivial⟩

theorem a29762 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0744.g29762 ⟨trivial, trivial, trivial, trivial⟩

theorem a29763 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0744.g29763 ⟨trivial, trivial, trivial, trivial⟩

theorem a29764 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0744.g29764 ⟨a29763, trivial⟩

theorem a29765 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 62 Block0744.g29765 ⟨a29764, trivial, trivial, trivial, trivial, trivial, a29762, trivial⟩

theorem a29766 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 50 Block0744.g29766 ⟨a29765, a29761, trivial, trivial, a29752, a29751, trivial, a29750, trivial⟩

theorem a29767 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0744.g29767 ⟨a29766, a29741, a29729, a29719, trivial, trivial⟩

theorem a29768 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0744.g29768 ⟨a29767, a29717, trivial⟩

theorem a29769 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0744.g29769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29770 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0744.g29770 ⟨a29769, trivial, trivial, trivial⟩

theorem a29771 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0744.g29771 ⟨trivial, trivial, a29770, trivial⟩

theorem a29772 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0744.g29772 ⟨trivial, trivial, a29771, trivial⟩

theorem a29773 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0744.g29773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29774 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0744.g29774 ⟨a29773, a29772, trivial⟩

theorem a29775 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0744.g29775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29776 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29776 ⟨trivial, a29775, trivial⟩

theorem a29777 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0744.g29777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29778 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0744.g29778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29779 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0744.g29779 ⟨trivial, trivial, a29778, trivial⟩

theorem a29780 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29780 ⟨trivial, a29779, trivial⟩

theorem a29781 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0744.g29781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29782 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0744.g29782 ⟨a29781, a29780, trivial, a29777, trivial, trivial, a29776, trivial⟩

theorem a29783 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0744.g29783 ⟨a29782, a29774, trivial⟩

theorem a29784 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0744.g29784 ⟨trivial, trivial, trivial, trivial⟩

theorem a29785 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29785 ⟨trivial, a29784, trivial⟩

theorem a29786 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0744.g29786 ⟨trivial, a29785, trivial, trivial⟩

theorem a29787 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0744.g29787 ⟨trivial, trivial, trivial, trivial⟩

theorem a29788 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29788 ⟨trivial, a29787, trivial⟩

theorem a29789 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0744.g29789 ⟨trivial, a29788, trivial, a29786, trivial⟩

theorem a29790 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0744.g29790 ⟨trivial, trivial, trivial⟩

theorem a29791 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0744.g29791 ⟨trivial, a29790, trivial⟩

theorem a29792 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0744.g29792 ⟨trivial, a29791, trivial, trivial⟩

theorem a29793 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0744.g29793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29794 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0744.g29794 ⟨trivial, trivial, a29793, trivial⟩

theorem a29795 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0744.g29795 ⟨trivial, trivial, a29794, trivial⟩

theorem a29796 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0744.g29796 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29797 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0744.g29797 ⟨a29796, a29795, trivial⟩

theorem a29798 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0744.g29798 ⟨trivial, trivial, trivial, trivial⟩

theorem a29799 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0744.g29799 ⟨trivial, trivial, a29798, trivial, trivial⟩

theorem a29800 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0745.g29800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29801 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0745.g29801 ⟨a29800, a29799, trivial⟩

theorem a29802 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29802 ⟨trivial, a29801, trivial⟩

theorem a29803 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0745.g29803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29804 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29804 ⟨trivial, a29803, trivial⟩

theorem a29805 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0745.g29805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29806 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0745.g29806 ⟨trivial, trivial, a29805, trivial⟩

theorem a29807 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29807 ⟨trivial, a29806, trivial⟩

theorem a29808 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0745.g29808 ⟨trivial, a29807, trivial, trivial, trivial, trivial, a29804, trivial⟩

theorem a29809 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0745.g29809 ⟨a29808, a29802, a29797, trivial⟩

theorem a29810 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29810 ⟨trivial, a29809, trivial⟩

theorem a29811 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0745.g29811 ⟨trivial, trivial, trivial, trivial⟩

theorem a29812 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29812 ⟨trivial, a29811, trivial⟩

theorem a29813 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0745.g29813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29814 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29814 ⟨trivial, a29813, trivial⟩

theorem a29815 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29815 ⟨trivial, a29814, trivial⟩

theorem a29816 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0745.g29816 ⟨trivial, a29815, a29812, trivial⟩

theorem a29817 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0745.g29817 ⟨trivial, trivial, trivial, trivial⟩

theorem a29818 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0745.g29818 ⟨trivial, trivial, trivial, a29817, trivial, trivial⟩

theorem a29819 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0745.g29819 ⟨trivial, trivial, trivial, trivial⟩

theorem a29820 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29820 ⟨trivial, a29819, trivial⟩

theorem a29821 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0745.g29821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29822 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29822 ⟨trivial, a29821, trivial⟩

theorem a29823 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29823 ⟨trivial, a29822, trivial⟩

theorem a29824 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0745.g29824 ⟨trivial, a29823, trivial, a29820, trivial⟩

theorem a29825 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29825 ⟨trivial, a29824, trivial⟩

theorem a29826 : GoodAt (mkPar 11 4) tab11 [8, 5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0745.g29826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29827 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 110 Block0745.g29827 ⟨a29826, a29825, trivial, trivial, a29818, trivial, trivial, trivial, a29816, trivial⟩

theorem a29828 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0745.g29828 ⟨a29827, a29810, a29792, a29789, trivial, a29783, trivial⟩

theorem a29829 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0745.g29829 ⟨a29828, a29768, trivial⟩

theorem a29830 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0745.g29830 ⟨trivial, trivial, trivial⟩

theorem a29831 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0745.g29831 ⟨trivial, a29830, trivial, trivial, trivial⟩

theorem a29832 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0745.g29832 ⟨a29831, trivial, trivial⟩

theorem a29833 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29833 ⟨trivial, a29832, trivial⟩

theorem a29834 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0745.g29834 ⟨trivial, trivial, a29833, trivial⟩

theorem a29835 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0745.g29835 ⟨trivial, trivial, trivial, trivial⟩

theorem a29836 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0745.g29836 ⟨a29835, trivial, trivial⟩

theorem a29837 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29837 ⟨trivial, a29836, trivial⟩

theorem a29838 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0745.g29838 ⟨trivial, a29837, trivial⟩

theorem a29839 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0745.g29839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29840 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0746.g29840 ⟨a29839, a29838, a29834, trivial⟩

theorem a29841 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0746.g29841 ⟨trivial, trivial, trivial⟩

theorem a29842 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0746.g29842 ⟨a29841, trivial⟩

theorem a29843 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0746.g29843 ⟨trivial, trivial, trivial⟩

theorem a29844 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29844 ⟨trivial, a29843, trivial⟩

theorem a29845 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29845 ⟨trivial, a29844, trivial⟩

theorem a29846 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0746.g29846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29847 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0746.g29847 ⟨a29846, a29845, trivial, trivial, trivial⟩

theorem a29848 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0746.g29848 ⟨a29847, a29842, trivial⟩

theorem a29849 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0746.g29849 ⟨trivial, trivial, trivial⟩

theorem a29850 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0746.g29850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29851 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0746.g29851 ⟨a29850, a29849, trivial⟩

theorem a29852 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29852 ⟨trivial, a29851, trivial⟩

theorem a29853 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0746.g29853 ⟨trivial, trivial, trivial⟩

theorem a29854 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29854 ⟨trivial, trivial, trivial, trivial⟩

theorem a29855 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29855 ⟨trivial, a29854, trivial⟩

theorem a29856 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0746.g29856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29857 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0746.g29857 ⟨a29856, a29855, trivial, trivial, a29853, trivial⟩

theorem a29858 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0746.g29858 ⟨a29857, a29852, a29848, trivial⟩

theorem a29859 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29859 ⟨trivial, trivial, trivial, trivial⟩

theorem a29860 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0746.g29860 ⟨trivial, trivial, a29859, trivial⟩

theorem a29861 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29861 ⟨trivial, a29860, trivial⟩

theorem a29862 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0746.g29862 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29863 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29863 ⟨trivial, a29862, trivial⟩

theorem a29864 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0746.g29864 ⟨trivial, a29863, trivial, trivial, trivial, trivial⟩

theorem a29865 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0746.g29865 ⟨a29864, a29861, trivial, trivial, trivial⟩

theorem a29866 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0746.g29866 ⟨a29865, trivial⟩

theorem a29867 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29867 ⟨trivial, trivial, trivial, trivial⟩

theorem a29868 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29868 ⟨trivial, trivial, trivial, trivial⟩

theorem a29869 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29869 ⟨trivial, trivial, trivial, trivial⟩

theorem a29870 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29870 ⟨trivial, a29869, trivial⟩

theorem a29871 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29871 ⟨trivial, trivial, trivial, trivial⟩

theorem a29872 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0746.g29872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29873 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29873 ⟨trivial, a29872, trivial⟩

theorem a29874 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0746.g29874 ⟨trivial, a29873, trivial, trivial, trivial, trivial, a29871, trivial⟩

theorem a29875 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0746.g29875 ⟨a29874, a29870, a29868, trivial⟩

theorem a29876 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29876 ⟨trivial, a29875, trivial⟩

theorem a29877 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0746.g29877 ⟨trivial, trivial, trivial, trivial⟩

theorem a29878 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0746.g29878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29879 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0746.g29879 ⟨trivial, a29878, trivial⟩

theorem a29880 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0747.g29880 ⟨trivial, a29879, trivial, trivial, trivial, a29877, trivial⟩

theorem a29881 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0747.g29881 ⟨a29880, a29876, trivial, a29867, trivial, trivial⟩

theorem a29882 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0747.g29882 ⟨a29881, a29866, trivial⟩

theorem a29883 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0747.g29883 ⟨trivial, trivial, trivial⟩

theorem a29884 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0747.g29884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29885 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 11 Block0747.g29885 ⟨a29884, trivial, a29883, trivial, trivial, trivial⟩

theorem a29886 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0747.g29886 ⟨a29885, trivial, trivial⟩

theorem a29887 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0747.g29887 ⟨trivial, trivial, trivial⟩

theorem a29888 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0747.g29888 ⟨trivial, trivial, trivial⟩

theorem a29889 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29889 ⟨trivial, a29888, trivial⟩

theorem a29890 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29890 ⟨trivial, a29889, trivial⟩

theorem a29891 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0747.g29891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29892 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0747.g29892 ⟨a29891, trivial, trivial, trivial⟩

theorem a29893 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29893 ⟨trivial, a29892, trivial⟩

theorem a29894 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0747.g29894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29895 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0747.g29895 ⟨a29894, a29893, a29890, trivial, trivial, a29887, trivial⟩

theorem a29896 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0747.g29896 ⟨a29895, a29886, trivial⟩

theorem a29897 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29897 ⟨trivial, a29896, trivial⟩

theorem a29898 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0747.g29898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29899 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0747.g29899 ⟨a29898, trivial, trivial⟩

theorem a29900 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0747.g29900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29901 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0747.g29901 ⟨a29900, a29899, trivial⟩

theorem a29902 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0747.g29902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29903 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0747.g29903 ⟨a29902, trivial, trivial⟩

theorem a29904 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0747.g29904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29905 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0747.g29905 ⟨a29904, trivial, trivial⟩

theorem a29906 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29906 ⟨trivial, a29905, trivial⟩

theorem a29907 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0747.g29907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29908 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0747.g29908 ⟨a29907, a29906, a29903, trivial⟩

theorem a29909 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29909 ⟨trivial, a29908, trivial⟩

theorem a29910 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0747.g29910 ⟨trivial, trivial, trivial, trivial⟩

theorem a29911 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0747.g29911 ⟨trivial, trivial, trivial, trivial⟩

theorem a29912 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29912 ⟨trivial, a29911, trivial⟩

theorem a29913 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0747.g29913 ⟨trivial, a29912, trivial, trivial, trivial⟩

theorem a29914 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29914 ⟨trivial, a29913, trivial⟩

theorem a29915 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0747.g29915 ⟨trivial, a29914, trivial, trivial, trivial, trivial, a29910, trivial⟩

theorem a29916 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0747.g29916 ⟨a29915, a29909, trivial, trivial, a29901, trivial⟩

theorem a29917 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0747.g29917 ⟨a29916, a29897, a29882, trivial⟩

theorem a29918 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0747.g29918 ⟨trivial, trivial, trivial, trivial⟩

theorem a29919 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0747.g29919 ⟨trivial, a29918, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
