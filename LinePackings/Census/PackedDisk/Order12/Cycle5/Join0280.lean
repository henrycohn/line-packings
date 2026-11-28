module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1120
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1121
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1122
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1123
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0279

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1120.g44800 ⟨a44799, trivial, trivial, trivial⟩

theorem a44801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1120.g44801 ⟨a44800, trivial, trivial⟩

theorem a44802 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1120.g44802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1120.g44803 ⟨a44802, trivial, trivial, trivial, trivial, trivial⟩

theorem a44804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1120.g44804 ⟨a44803, a44801, trivial⟩

theorem a44805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1120.g44805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1120.g44806 ⟨a44805, trivial, trivial⟩

theorem a44807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44807 ⟨trivial, a44806, trivial⟩

theorem a44808 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44808 ⟨trivial, a44807, trivial⟩

theorem a44809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1120.g44809 ⟨trivial, trivial, trivial, trivial⟩

theorem a44810 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1120.g44810 ⟨trivial, trivial, trivial, trivial⟩

theorem a44811 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44811 ⟨trivial, a44810, trivial⟩

theorem a44812 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1120.g44812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44813 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1120.g44813 ⟨a44812, a44811, trivial, trivial, trivial, a44809, trivial⟩

theorem a44814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1120.g44814 ⟨a44813, a44808, a44804, trivial⟩

theorem a44815 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1120.g44815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44816 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1120.g44816 ⟨a44815, trivial, trivial, trivial, trivial⟩

theorem a44817 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1120.g44817 ⟨trivial, trivial, a44816, trivial⟩

theorem a44818 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1120.g44818 ⟨trivial, trivial, trivial, trivial⟩

theorem a44819 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1120.g44819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44820 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1120.g44820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a44819, trivial⟩

theorem a44821 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1120.g44821 ⟨a44820, a44818, a44817, trivial⟩

theorem a44822 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44822 ⟨trivial, a44821, trivial⟩

theorem a44823 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1120.g44823 ⟨trivial, trivial, trivial, trivial⟩

theorem a44824 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1120.g44824 ⟨trivial, trivial, trivial, a44823, trivial⟩

theorem a44825 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44825 ⟨trivial, a44824, trivial⟩

theorem a44826 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1120.g44826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44827 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1120.g44827 ⟨a44826, trivial⟩

theorem a44828 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1120.g44828 ⟨a44827, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44829 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1120.g44829 ⟨a44828, a44825, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1120.g44830 ⟨a44829, a44822, trivial, trivial, trivial⟩

theorem a44831 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1120.g44831 ⟨a44830, trivial, trivial⟩

theorem a44832 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1120.g44832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44833 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1120.g44833 ⟨a44832, a44831, trivial⟩

theorem a44834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1120.g44834 ⟨trivial, trivial, trivial, trivial⟩

theorem a44835 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1120.g44835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1120.g44836 ⟨a44835, trivial, trivial, trivial⟩

theorem a44837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44837 ⟨trivial, a44836, trivial⟩

theorem a44838 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1120.g44838 ⟨trivial, a44837, trivial, trivial⟩

theorem a44839 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1120.g44839 ⟨trivial, a44838, trivial⟩

theorem a44840 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44840 ⟨trivial, a44839, trivial⟩

theorem a44841 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44841 ⟨trivial, trivial, trivial, trivial⟩

theorem a44842 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44842 ⟨trivial, a44841, trivial⟩

theorem a44843 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1121.g44843 ⟨trivial, a44842, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44844 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1121.g44844 ⟨a44843, a44840, trivial, trivial, a44834, trivial⟩

theorem a44845 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1121.g44845 ⟨a44844, a44833, trivial⟩

theorem a44846 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44846 ⟨trivial, a44845, trivial⟩

theorem a44847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1121.g44847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1121.g44848 ⟨a44847, trivial, trivial⟩

theorem a44849 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1121.g44849 ⟨trivial, trivial, a44848, trivial⟩

theorem a44850 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44850 ⟨trivial, trivial, trivial, trivial⟩

theorem a44851 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44851 ⟨trivial, a44850, trivial⟩

theorem a44852 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1121.g44852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44853 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1121.g44853 ⟨a44852, a44851, trivial, a44849, trivial⟩

theorem a44854 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1121.g44854 ⟨trivial, trivial, trivial⟩

theorem a44855 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44855 ⟨trivial, a44854, trivial⟩

theorem a44856 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1121.g44856 ⟨trivial, a44855, trivial, trivial⟩

theorem a44857 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44857 ⟨trivial, trivial, trivial, trivial⟩

theorem a44858 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44858 ⟨trivial, a44857, trivial⟩

theorem a44859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1121.g44859 ⟨trivial, a44858, trivial, trivial, trivial, trivial⟩

theorem a44860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1121.g44860 ⟨a44859, trivial, trivial⟩

theorem a44861 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44861 ⟨trivial, a44860, trivial⟩

theorem a44862 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1121.g44862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44863 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1121.g44863 ⟨a44862, trivial, trivial⟩

theorem a44864 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44864 ⟨trivial, a44863, trivial⟩

theorem a44865 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44865 ⟨trivial, a44864, trivial⟩

theorem a44866 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44866 ⟨trivial, trivial, trivial, trivial⟩

theorem a44867 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44867 ⟨trivial, a44866, trivial⟩

theorem a44868 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1121.g44868 ⟨trivial, a44867, trivial, trivial, trivial, trivial, trivial⟩

theorem a44869 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1121.g44869 ⟨a44868, a44865, a44861, trivial⟩

theorem a44870 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44870 ⟨trivial, a44869, trivial⟩

theorem a44871 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44871 ⟨trivial, trivial, trivial, trivial⟩

theorem a44872 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1121.g44872 ⟨a44871, trivial⟩

theorem a44873 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1121.g44873 ⟨trivial, a44872, trivial, trivial⟩

theorem a44874 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1121.g44874 ⟨trivial, trivial, a44873, trivial, trivial⟩

theorem a44875 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44875 ⟨trivial, trivial, trivial, trivial⟩

theorem a44876 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1121.g44876 ⟨trivial, a44875, trivial⟩

theorem a44877 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1121.g44877 ⟨trivial, a44876, trivial, trivial⟩

theorem a44878 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44878 ⟨trivial, trivial, trivial, trivial⟩

theorem a44879 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1121.g44879 ⟨trivial, trivial, trivial, trivial⟩

theorem a44880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1122.g44880 ⟨trivial, trivial, a44879, trivial⟩

theorem a44881 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44881 ⟨trivial, a44880, trivial⟩

theorem a44882 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1122.g44882 ⟨trivial, a44881, trivial, a44878, trivial⟩

theorem a44883 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44883 ⟨trivial, a44882, trivial⟩

theorem a44884 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1122.g44884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44885 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 175 Block1122.g44885 ⟨a44884, a44883, trivial, a44877, trivial, a44874, trivial, trivial, trivial, trivial, trivial⟩

theorem a44886 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1122.g44886 ⟨a44885, a44870, trivial, a44856, trivial, trivial, trivial, a44853, trivial⟩

theorem a44887 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1122.g44887 ⟨a44886, a44846, trivial, trivial, a44814, trivial⟩

theorem a44888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1122.g44888 ⟨a44887, a44784, trivial⟩

theorem a44889 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1122.g44889 ⟨trivial, trivial, trivial, trivial⟩

theorem a44890 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44890 ⟨trivial, a44889, trivial⟩

theorem a44891 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1122.g44891 ⟨trivial, trivial, trivial, trivial⟩

theorem a44892 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1122.g44892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a44891, trivial⟩

theorem a44893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1122.g44893 ⟨a44892, a44890, trivial, trivial, trivial, trivial⟩

theorem a44894 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1122.g44894 ⟨trivial, trivial, trivial, trivial⟩

theorem a44895 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44895 ⟨trivial, a44894, trivial⟩

theorem a44896 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1122.g44896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1122.g44897 ⟨a44896, a44895, trivial, trivial, trivial, trivial⟩

theorem a44898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44898 ⟨trivial, a44897, trivial⟩

theorem a44899 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1122.g44899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44900 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1122.g44900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44901 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44901 ⟨trivial, a44900, trivial⟩

theorem a44902 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1122.g44902 ⟨trivial, a44901, trivial, trivial, trivial, trivial, a44899, trivial⟩

theorem a44903 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1122.g44903 ⟨a44902, a44898, a44893, trivial⟩

theorem a44904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1122.g44904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44905 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1122.g44905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44906 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44906 ⟨trivial, a44905, trivial⟩

theorem a44907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1122.g44907 ⟨trivial, a44906, trivial, a44904, trivial⟩

theorem a44908 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1122.g44908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44909 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44909 ⟨trivial, a44908, trivial⟩

theorem a44910 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1122.g44910 ⟨trivial, a44909, trivial, trivial, trivial⟩

theorem a44911 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44911 ⟨trivial, a44910, trivial⟩

theorem a44912 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1122.g44912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44913 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1122.g44913 ⟨a44912, a44911, trivial, trivial, trivial, a44907, trivial⟩

theorem a44914 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1122.g44914 ⟨a44913, trivial, a44903, trivial⟩

theorem a44915 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1122.g44915 ⟨a44914, trivial⟩

theorem a44916 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1122.g44916 ⟨trivial, trivial, trivial, trivial⟩

theorem a44917 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1122.g44917 ⟨trivial, a44916, trivial⟩

theorem a44918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1122.g44918 ⟨trivial, a44917, trivial, trivial, trivial, trivial⟩

theorem a44919 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1122.g44919 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44920 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44920 ⟨trivial, a44919, trivial⟩

theorem a44921 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1123.g44921 ⟨trivial, a44920, a44918, trivial⟩

theorem a44922 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1123.g44922 ⟨trivial, trivial, a44921, trivial⟩

theorem a44923 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1123.g44923 ⟨a44922, trivial⟩

theorem a44924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1123.g44924 ⟨a44923, a44915, trivial, trivial, trivial⟩

theorem a44925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1123.g44925 ⟨a44924, trivial, trivial⟩

theorem a44926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1123.g44926 ⟨a44925, trivial⟩

theorem a44927 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1123.g44927 ⟨trivial, trivial, trivial, trivial⟩

theorem a44928 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44928 ⟨trivial, a44927, trivial⟩

theorem a44929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1123.g44929 ⟨trivial, a44928, trivial, trivial, trivial, trivial, trivial⟩

theorem a44930 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1123.g44930 ⟨a44929, trivial, trivial⟩

theorem a44931 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1123.g44931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1123.g44932 ⟨a44931, trivial, trivial, trivial, trivial⟩

theorem a44933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1123.g44933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1123.g44934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a44933, trivial⟩

theorem a44935 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1123.g44935 ⟨a44934, a44932, trivial⟩

theorem a44936 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1123.g44936 ⟨trivial, trivial, trivial, trivial⟩

theorem a44937 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1123.g44937 ⟨trivial, trivial, trivial, trivial, trivial, a44936, trivial⟩

theorem a44938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1123.g44938 ⟨a44937, trivial, a44935, trivial⟩

theorem a44939 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44939 ⟨trivial, a44938, trivial⟩

theorem a44940 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1123.g44940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44941 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1123.g44941 ⟨trivial, trivial, trivial, trivial⟩

theorem a44942 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1123.g44942 ⟨trivial, trivial, trivial, a44941, trivial⟩

theorem a44943 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44943 ⟨trivial, a44942, trivial⟩

theorem a44944 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1123.g44944 ⟨trivial, a44943, trivial, trivial, trivial, trivial, a44940, trivial⟩

theorem a44945 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1123.g44945 ⟨a44944, a44939, trivial, trivial⟩

theorem a44946 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44946 ⟨trivial, a44945, trivial⟩

theorem a44947 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1123.g44947 ⟨trivial, trivial, trivial, trivial⟩

theorem a44948 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1123.g44948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44949 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1123.g44949 ⟨trivial, trivial, a44948, trivial⟩

theorem a44950 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1123.g44950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44951 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1123.g44951 ⟨a44950, trivial, trivial, a44949, trivial⟩

theorem a44952 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1123.g44952 ⟨trivial, a44951, trivial⟩

theorem a44953 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1123.g44953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44954 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1123.g44954 ⟨a44953, a44952, trivial, trivial, trivial⟩

theorem a44955 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1123.g44955 ⟨a44954, trivial⟩

theorem a44956 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1123.g44956 ⟨trivial, a44955, trivial, trivial, trivial, a44947, trivial⟩

theorem a44957 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1123.g44957 ⟨a44956, a44946, trivial, trivial, a44930, trivial⟩

theorem a44958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1123.g44958 ⟨a44957, trivial, trivial⟩

theorem a44959 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1123.g44959 ⟨a44958, a44926, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
