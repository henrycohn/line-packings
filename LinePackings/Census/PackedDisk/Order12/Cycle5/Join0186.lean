module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0744
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0745
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0746
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0747
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0185

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a29760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0744.g29760 ⟨trivial, trivial, trivial, trivial⟩

theorem a29761 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0744.g29761 ⟨trivial, trivial, trivial⟩

theorem a29762 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0744.g29762 ⟨a29761, trivial⟩

theorem a29763 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0744.g29763 ⟨trivial, a29762, trivial, trivial, trivial⟩

theorem a29764 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0744.g29764 ⟨a29763, trivial, a29760, trivial⟩

theorem a29765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0744.g29765 ⟨a29764, trivial⟩

theorem a29766 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0744.g29766 ⟨trivial, trivial, trivial⟩

theorem a29767 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29767 ⟨trivial, a29766, trivial⟩

theorem a29768 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0744.g29768 ⟨trivial, a29767, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29769 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29769 ⟨a29768, trivial, trivial⟩

theorem a29770 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29770 ⟨trivial, a29769, trivial⟩

theorem a29771 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0744.g29771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0744.g29772 ⟨a29771, a29770, trivial, trivial, trivial⟩

theorem a29773 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0744.g29773 ⟨a29772, a29765, trivial⟩

theorem a29774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0744.g29774 ⟨trivial, trivial, trivial⟩

theorem a29775 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0744.g29775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29776 ⟨a29775, trivial, trivial⟩

theorem a29777 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29777 ⟨trivial, a29776, trivial⟩

theorem a29778 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0744.g29778 ⟨trivial, a29777, trivial, trivial⟩

theorem a29779 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29779 ⟨trivial, a29778, trivial⟩

theorem a29780 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0744.g29780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0744.g29781 ⟨a29780, a29779, trivial, trivial, a29774, trivial⟩

theorem a29782 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0744.g29782 ⟨a29781, a29773, trivial⟩

theorem a29783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0744.g29783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29784 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29784 ⟨a29783, trivial, trivial⟩

theorem a29785 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29785 ⟨trivial, a29784, trivial⟩

theorem a29786 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29786 ⟨trivial, a29785, trivial⟩

theorem a29787 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0744.g29787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0744.g29788 ⟨a29787, a29786, trivial, trivial, trivial⟩

theorem a29789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29789 ⟨a29788, trivial, trivial⟩

theorem a29790 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0744.g29790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29791 ⟨a29790, trivial, trivial⟩

theorem a29792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0744.g29792 ⟨trivial, trivial, trivial⟩

theorem a29793 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29793 ⟨trivial, a29792, trivial⟩

theorem a29794 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0744.g29794 ⟨trivial, a29793, trivial, trivial⟩

theorem a29795 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29795 ⟨trivial, a29794, trivial⟩

theorem a29796 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29796 ⟨trivial, a29795, trivial⟩

theorem a29797 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0744.g29797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29798 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0744.g29798 ⟨a29797, trivial, trivial⟩

theorem a29799 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0744.g29799 ⟨trivial, a29798, trivial⟩

theorem a29800 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0745.g29801 ⟨a29800, a29799, a29796, trivial, trivial, a29791, trivial⟩

theorem a29802 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0745.g29802 ⟨a29801, a29789, trivial⟩

theorem a29803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0745.g29803 ⟨trivial, trivial, trivial, trivial⟩

theorem a29804 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29805 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0745.g29805 ⟨a29804, trivial, trivial, trivial, a29803, trivial⟩

theorem a29806 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0745.g29806 ⟨a29805, a29802, trivial⟩

theorem a29807 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29807 ⟨trivial, a29806, trivial⟩

theorem a29808 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0745.g29808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29809 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0745.g29809 ⟨a29808, trivial, trivial⟩

theorem a29810 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29811 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0745.g29811 ⟨a29810, a29809, trivial⟩

theorem a29812 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0745.g29812 ⟨trivial, trivial, trivial⟩

theorem a29813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0745.g29813 ⟨trivial, a29812, a29811, trivial⟩

theorem a29814 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0745.g29814 ⟨trivial, trivial, trivial, trivial⟩

theorem a29815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0745.g29815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29816 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0745.g29816 ⟨a29815, trivial, trivial⟩

theorem a29817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0745.g29818 ⟨a29817, trivial, trivial⟩

theorem a29819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29819 ⟨trivial, a29818, trivial⟩

theorem a29820 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29821 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0745.g29821 ⟨a29820, a29819, a29816, trivial⟩

theorem a29822 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0745.g29823 ⟨a29822, trivial, trivial⟩

theorem a29824 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29824 ⟨trivial, a29823, trivial⟩

theorem a29825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0745.g29825 ⟨trivial, a29824, trivial, trivial⟩

theorem a29826 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29826 ⟨trivial, a29825, trivial⟩

theorem a29827 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0745.g29827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29828 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0745.g29828 ⟨a29827, a29826, a29821, trivial⟩

theorem a29829 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29829 ⟨trivial, a29828, trivial⟩

theorem a29830 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0745.g29830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29831 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29831 ⟨trivial, a29830, trivial⟩

theorem a29832 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0745.g29832 ⟨trivial, a29831, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29833 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0745.g29833 ⟨a29832, a29829, a29814, trivial, trivial, a29813, trivial⟩

theorem a29834 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0745.g29834 ⟨a29833, a29807, a29782, trivial⟩

theorem a29835 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0745.g29835 ⟨a29834, trivial⟩

theorem a29836 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0745.g29836 ⟨a29835, a29759, trivial⟩

theorem a29837 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0745.g29837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29838 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0745.g29838 ⟨trivial, a29837, trivial⟩

theorem a29839 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0745.g29839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0746.g29840 ⟨a29839, a29838, trivial, trivial, trivial⟩

theorem a29841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0746.g29841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0746.g29842 ⟨a29841, a29840, trivial⟩

theorem a29843 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0746.g29843 ⟨a29842, trivial⟩

theorem a29844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0746.g29844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29845 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29845 ⟨trivial, a29844, trivial⟩

theorem a29846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0746.g29846 ⟨trivial, a29845, trivial, trivial, trivial⟩

theorem a29847 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0746.g29847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0746.g29848 ⟨a29847, a29846, trivial⟩

theorem a29849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0746.g29849 ⟨a29848, trivial⟩

theorem a29850 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0746.g29850 ⟨trivial, a29849, a29843, trivial⟩

theorem a29851 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0746.g29851 ⟨trivial, trivial, trivial⟩

theorem a29852 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0746.g29852 ⟨a29851, trivial⟩

theorem a29853 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0746.g29853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29854 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29854 ⟨trivial, a29853, trivial⟩

theorem a29855 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0746.g29855 ⟨trivial, a29854, trivial, trivial, trivial, trivial⟩

theorem a29856 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29856 ⟨trivial, a29855, trivial⟩

theorem a29857 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0746.g29857 ⟨a29856, trivial⟩

theorem a29858 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0746.g29858 ⟨trivial, a29857, a29852, trivial, trivial, trivial⟩

theorem a29859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0746.g29859 ⟨a29858, trivial, a29850, trivial⟩

theorem a29860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0746.g29860 ⟨a29859, trivial⟩

theorem a29861 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0746.g29861 ⟨trivial, trivial, trivial, trivial⟩

theorem a29862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0746.g29862 ⟨trivial, trivial, trivial, trivial⟩

theorem a29863 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0746.g29863 ⟨trivial, trivial, trivial, trivial⟩

theorem a29864 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0746.g29864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29865 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29865 ⟨trivial, a29864, trivial⟩

theorem a29866 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0746.g29866 ⟨trivial, a29865, trivial, trivial, trivial, trivial⟩

theorem a29867 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29867 ⟨trivial, a29866, trivial⟩

theorem a29868 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29868 ⟨trivial, a29867, trivial⟩

theorem a29869 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0746.g29869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29870 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0746.g29870 ⟨a29869, a29868, a29863, trivial, trivial, trivial, a29862, trivial⟩

theorem a29871 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0746.g29871 ⟨a29870, trivial, trivial⟩

theorem a29872 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29872 ⟨trivial, a29871, trivial⟩

theorem a29873 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0746.g29873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0746.g29874 ⟨trivial, trivial, trivial⟩

theorem a29875 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29875 ⟨trivial, a29874, trivial⟩

theorem a29876 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0746.g29876 ⟨trivial, a29875, trivial, trivial⟩

theorem a29877 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0746.g29877 ⟨trivial, a29876, trivial⟩

theorem a29878 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 43 Block0746.g29878 ⟨trivial, a29877, trivial, a29873, trivial, trivial, trivial⟩

theorem a29879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0746.g29879 ⟨a29878, a29872, a29861, trivial, trivial⟩

theorem a29880 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0747.g29880 ⟨a29879, a29860, trivial⟩

theorem a29881 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0747.g29881 ⟨trivial, trivial, trivial, trivial⟩

theorem a29882 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29882 ⟨trivial, a29881, trivial⟩

theorem a29883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0747.g29883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29884 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29884 ⟨trivial, a29883, trivial⟩

theorem a29885 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29885 ⟨trivial, a29884, trivial⟩

theorem a29886 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29886 ⟨trivial, a29885, trivial⟩

theorem a29887 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0747.g29887 ⟨trivial, trivial, trivial, trivial⟩

theorem a29888 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29888 ⟨trivial, a29887, trivial⟩

theorem a29889 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29889 ⟨trivial, a29888, trivial⟩

theorem a29890 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0747.g29890 ⟨trivial, trivial, a29889, trivial, trivial, trivial, trivial, trivial⟩

theorem a29891 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0747.g29891 ⟨a29890, a29886, trivial, trivial, a29882, trivial⟩

theorem a29892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0747.g29892 ⟨a29891, trivial, trivial⟩

theorem a29893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0747.g29893 ⟨trivial, trivial, trivial, trivial⟩

theorem a29894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0747.g29894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29895 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0747.g29895 ⟨a29894, trivial, trivial, trivial, a29893, trivial⟩

theorem a29896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0747.g29896 ⟨a29895, a29892, trivial⟩

theorem a29897 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0747.g29897 ⟨trivial, trivial, trivial⟩

theorem a29898 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29898 ⟨trivial, a29897, trivial⟩

theorem a29899 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0747.g29899 ⟨a29898, trivial⟩

theorem a29900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0747.g29900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29901 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0747.g29901 ⟨a29900, trivial, trivial⟩

theorem a29902 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29902 ⟨trivial, a29901, trivial⟩

theorem a29903 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0747.g29903 ⟨trivial, trivial, trivial⟩

theorem a29904 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0747.g29904 ⟨trivial, a29903, trivial⟩

theorem a29905 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0747.g29905 ⟨trivial, a29904, a29902, trivial⟩

theorem a29906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0747.g29906 ⟨a29905, a29899, a29896, trivial⟩

theorem a29907 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0747.g29907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0747.g29908 ⟨a29907, trivial, trivial, trivial, trivial⟩

theorem a29909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0747.g29909 ⟨trivial, trivial, a29908, trivial⟩

theorem a29910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0747.g29910 ⟨trivial, trivial, trivial, trivial⟩

theorem a29911 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0747.g29911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29912 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0747.g29912 ⟨a29911, a29910, trivial⟩

theorem a29913 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0747.g29913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29914 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0747.g29914 ⟨trivial, trivial, a29913, trivial⟩

theorem a29915 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0747.g29915 ⟨trivial, trivial, a29914, trivial⟩

theorem a29916 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0747.g29916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29917 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0747.g29917 ⟨a29916, trivial, trivial, trivial, trivial, trivial, a29915, trivial⟩

theorem a29918 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0747.g29918 ⟨a29917, a29912, a29909, trivial, trivial⟩

theorem a29919 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0747.g29919 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
