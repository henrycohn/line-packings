module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0596
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0597
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0598
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0599
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0148

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a23840 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0596.g23840 ⟨a23839, a23838, trivial⟩

theorem a23841 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0596.g23841 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0596.g23842 ⟨trivial, trivial, a23841, trivial⟩

theorem a23843 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23843 ⟨trivial, a23842, trivial⟩

theorem a23844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23844 ⟨trivial, a23843, trivial⟩

theorem a23845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0596.g23845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23846 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23846 ⟨trivial, a23845, trivial⟩

theorem a23847 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23847 ⟨trivial, a23846, trivial⟩

theorem a23848 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23848 ⟨trivial, a23847, trivial⟩

theorem a23849 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0596.g23849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23850 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0596.g23850 ⟨a23849, a23848, trivial, trivial, trivial, trivial, a23844, trivial⟩

theorem a23851 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0596.g23851 ⟨a23850, a23840, trivial, trivial⟩

theorem a23852 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0596.g23852 ⟨trivial, trivial, trivial⟩

theorem a23853 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0596.g23853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0596.g23854 ⟨a23853, a23852, trivial, trivial⟩

theorem a23855 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23855 ⟨trivial, a23854, trivial⟩

theorem a23856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0596.g23856 ⟨trivial, trivial, trivial, trivial⟩

theorem a23857 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23857 ⟨trivial, a23856, trivial⟩

theorem a23858 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23858 ⟨trivial, a23857, trivial⟩

theorem a23859 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23859 ⟨trivial, a23858, trivial⟩

theorem a23860 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0596.g23860 ⟨trivial, a23859, trivial, trivial, trivial⟩

theorem a23861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0596.g23861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23862 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23862 ⟨trivial, a23861, trivial⟩

theorem a23863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23863 ⟨trivial, a23862, trivial⟩

theorem a23864 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23864 ⟨trivial, a23863, trivial⟩

theorem a23865 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0596.g23865 ⟨trivial, a23864, trivial, trivial, trivial⟩

theorem a23866 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23866 ⟨trivial, a23865, trivial⟩

theorem a23867 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0596.g23867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23868 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0596.g23868 ⟨a23867, a23866, trivial, trivial, trivial, trivial, a23860, trivial⟩

theorem a23869 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0596.g23869 ⟨a23868, a23855, a23851, trivial⟩

theorem a23870 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0596.g23870 ⟨trivial, trivial, trivial⟩

theorem a23871 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0596.g23871 ⟨trivial, trivial, trivial, trivial⟩

theorem a23872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0596.g23872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23873 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23873 ⟨trivial, a23872, trivial⟩

theorem a23874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0596.g23874 ⟨trivial, trivial, trivial, trivial⟩

theorem a23875 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0596.g23875 ⟨trivial, trivial, trivial, trivial, trivial, a23874, trivial⟩

theorem a23876 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0596.g23876 ⟨a23875, a23873, trivial⟩

theorem a23877 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0596.g23877 ⟨trivial, a23876, trivial⟩

theorem a23878 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0596.g23878 ⟨trivial, trivial, trivial⟩

theorem a23879 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0596.g23879 ⟨trivial, trivial, trivial, trivial⟩

theorem a23880 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23880 ⟨trivial, a23879, trivial⟩

theorem a23881 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0597.g23881 ⟨trivial, a23880, trivial, trivial, trivial, trivial, trivial, a23878, trivial⟩

theorem a23882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0597.g23882 ⟨a23881, a23877, a23871, trivial, trivial, trivial⟩

theorem a23883 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0597.g23883 ⟨trivial, trivial, trivial⟩

theorem a23884 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23884 ⟨trivial, a23883, trivial⟩

theorem a23885 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23885 ⟨trivial, a23884, trivial⟩

theorem a23886 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0597.g23886 ⟨trivial, trivial, trivial⟩

theorem a23887 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0597.g23887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23888 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0597.g23888 ⟨a23887, a23886, trivial⟩

theorem a23889 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23889 ⟨trivial, a23888, trivial⟩

theorem a23890 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0597.g23890 ⟨trivial, trivial, trivial, trivial⟩

theorem a23891 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0597.g23891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a23890, trivial⟩

theorem a23892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0597.g23892 ⟨a23891, a23889, a23885, trivial, trivial, trivial⟩

theorem a23893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23893 ⟨trivial, a23892, trivial⟩

theorem a23894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0597.g23894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23895 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0597.g23895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23896 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23896 ⟨trivial, a23895, trivial⟩

theorem a23897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0597.g23897 ⟨trivial, a23896, trivial, trivial, trivial, trivial, a23894, trivial⟩

theorem a23898 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0597.g23898 ⟨a23897, a23893, a23882, trivial⟩

theorem a23899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0597.g23899 ⟨trivial, trivial, trivial, trivial⟩

theorem a23900 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0597.g23900 ⟨a23899, trivial⟩

theorem a23901 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0597.g23901 ⟨a23900, a23898, trivial⟩

theorem a23902 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0597.g23902 ⟨trivial, trivial, trivial, trivial⟩

theorem a23903 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0597.g23903 ⟨trivial, trivial, trivial, trivial⟩

theorem a23904 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0597.g23904 ⟨a23903, trivial⟩

theorem a23905 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0597.g23905 ⟨trivial, a23904, a23902, trivial⟩

theorem a23906 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0597.g23906 ⟨a23905, a23901, trivial⟩

theorem a23907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0597.g23907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0597.g23908 ⟨trivial, trivial, trivial, a23907, trivial⟩

theorem a23909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23909 ⟨trivial, a23908, trivial⟩

theorem a23910 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0597.g23910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23911 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0597.g23911 ⟨a23910, a23909, trivial⟩

theorem a23912 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23912 ⟨trivial, a23911, trivial⟩

theorem a23913 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0597.g23913 ⟨trivial, trivial, trivial⟩

theorem a23914 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0597.g23914 ⟨trivial, trivial, trivial⟩

theorem a23915 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0597.g23915 ⟨trivial, trivial, a23914, trivial⟩

theorem a23916 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0597.g23916 ⟨trivial, a23915, trivial⟩

theorem a23917 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0597.g23917 ⟨trivial, a23916, trivial, trivial, trivial, trivial, trivial, a23913, trivial⟩

theorem a23918 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0597.g23918 ⟨a23917, a23912, trivial, trivial, trivial⟩

theorem a23919 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0597.g23919 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23920 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0598.g23920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23921 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23921 ⟨trivial, a23920, trivial⟩

theorem a23922 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0598.g23922 ⟨trivial, a23921, trivial, trivial, trivial, a23919, trivial⟩

theorem a23923 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0598.g23923 ⟨a23922, a23918, trivial⟩

theorem a23924 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23924 ⟨trivial, a23923, trivial⟩

theorem a23925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0598.g23925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23926 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23926 ⟨trivial, a23925, trivial⟩

theorem a23927 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23927 ⟨trivial, a23926, trivial⟩

theorem a23928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23928 ⟨trivial, a23927, trivial⟩

theorem a23929 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0598.g23929 ⟨trivial, a23928, trivial, trivial, trivial⟩

theorem a23930 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0598.g23930 ⟨trivial, trivial, trivial⟩

theorem a23931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23931 ⟨trivial, a23930, trivial⟩

theorem a23932 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23932 ⟨trivial, a23931, trivial⟩

theorem a23933 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0598.g23933 ⟨trivial, a23932, trivial, trivial, trivial⟩

theorem a23934 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23934 ⟨trivial, a23933, trivial⟩

theorem a23935 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0598.g23935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23936 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0598.g23936 ⟨a23935, a23934, trivial, a23929, trivial⟩

theorem a23937 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0598.g23937 ⟨trivial, trivial, trivial⟩

theorem a23938 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0598.g23938 ⟨trivial, a23937, trivial, trivial, trivial, trivial, trivial⟩

theorem a23939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0598.g23939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23940 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23940 ⟨trivial, a23939, trivial⟩

theorem a23941 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0598.g23941 ⟨trivial, a23940, trivial, a23938, trivial⟩

theorem a23942 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0598.g23942 ⟨a23941, trivial⟩

theorem a23943 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23943 ⟨trivial, a23942, trivial⟩

theorem a23944 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0598.g23944 ⟨trivial, trivial, trivial⟩

theorem a23945 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23945 ⟨trivial, a23944, trivial⟩

theorem a23946 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0598.g23946 ⟨trivial, a23945, trivial, trivial, trivial, trivial⟩

theorem a23947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0598.g23947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23948 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23948 ⟨trivial, a23947, trivial⟩

theorem a23949 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0598.g23949 ⟨trivial, a23948, a23946, trivial⟩

theorem a23950 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23950 ⟨trivial, a23949, trivial⟩

theorem a23951 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0598.g23951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23952 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0598.g23952 ⟨trivial, trivial, trivial, trivial, trivial, a23951, trivial⟩

theorem a23953 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0598.g23953 ⟨a23952, a23950, a23943, trivial, trivial, trivial, a23936, trivial⟩

theorem a23954 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0598.g23954 ⟨a23953, a23924, a23906, a23870, trivial, trivial, a23869, trivial⟩

theorem a23955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0598.g23955 ⟨a23954, a23836, trivial, trivial, a23768, trivial⟩

theorem a23956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0598.g23956 ⟨a23955, trivial, trivial⟩

theorem a23957 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0598.g23957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0598.g23958 ⟨a23957, trivial, trivial⟩

theorem a23959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0598.g23959 ⟨trivial, a23958, trivial⟩

theorem a23960 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0599.g23960 ⟨trivial, trivial, trivial, trivial⟩

theorem a23961 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0599.g23961 ⟨trivial, trivial, a23960, trivial⟩

theorem a23962 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23962 ⟨trivial, a23961, trivial⟩

theorem a23963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23963 ⟨trivial, a23962, trivial⟩

theorem a23964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0599.g23964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23965 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23965 ⟨trivial, a23964, trivial⟩

theorem a23966 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0599.g23966 ⟨trivial, trivial, a23965, trivial⟩

theorem a23967 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0599.g23967 ⟨trivial, trivial, trivial⟩

theorem a23968 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23968 ⟨trivial, a23967, trivial⟩

theorem a23969 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0599.g23969 ⟨trivial, a23968, trivial, trivial, trivial, trivial, trivial, a23966, trivial⟩

theorem a23970 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0599.g23970 ⟨a23969, trivial, trivial, trivial, trivial, a23963, trivial⟩

theorem a23971 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0599.g23971 ⟨a23970, a23959, trivial, trivial⟩

theorem a23972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0599.g23972 ⟨trivial, trivial, trivial⟩

theorem a23973 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23973 ⟨trivial, a23972, trivial⟩

theorem a23974 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0599.g23974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23975 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0599.g23975 ⟨a23974, a23973, trivial, trivial, trivial⟩

theorem a23976 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0599.g23976 ⟨trivial, trivial, trivial, trivial⟩

theorem a23977 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23977 ⟨trivial, a23976, trivial⟩

theorem a23978 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0599.g23978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23979 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0599.g23979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a23978, trivial⟩

theorem a23980 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0599.g23980 ⟨a23979, a23977, trivial, trivial, trivial, a23975, trivial⟩

theorem a23981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0599.g23981 ⟨a23980, a23971, trivial⟩

theorem a23982 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23982 ⟨trivial, a23981, trivial⟩

theorem a23983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0599.g23983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0599.g23984 ⟨a23983, trivial, trivial⟩

theorem a23985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23985 ⟨trivial, a23984, trivial⟩

theorem a23986 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0599.g23986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23987 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0599.g23987 ⟨a23986, a23985, trivial, trivial⟩

theorem a23988 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0599.g23988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23989 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0599.g23989 ⟨a23988, trivial, a23987, trivial⟩

theorem a23990 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0599.g23990 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23991 ⟨trivial, a23990, trivial⟩

theorem a23992 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23992 ⟨trivial, a23991, trivial⟩

theorem a23993 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0599.g23993 ⟨trivial, a23992, trivial, trivial⟩

theorem a23994 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23994 ⟨trivial, a23993, trivial⟩

theorem a23995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0599.g23995 ⟨trivial, trivial, trivial, trivial⟩

theorem a23996 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23996 ⟨trivial, a23995, trivial⟩

theorem a23997 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0599.g23997 ⟨trivial, trivial, trivial⟩

theorem a23998 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0599.g23998 ⟨trivial, a23997, trivial⟩

theorem a23999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0599.g23999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
