module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0596
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0597
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0598
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0599
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0148

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a23840 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0596.g23840 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23841 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0596.g23841 ⟨a23840, trivial, trivial, trivial, trivial⟩

theorem a23842 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23842 ⟨trivial, a23841, trivial⟩

theorem a23843 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0596.g23843 ⟨a23842, a23839, trivial⟩

theorem a23844 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23845 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23845 ⟨trivial, a23844, trivial⟩

theorem a23846 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23847 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0596.g23847 ⟨trivial, trivial, a23846, trivial, trivial⟩

theorem a23848 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23849 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0596.g23849 ⟨a23848, trivial⟩

theorem a23850 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23851 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0596.g23851 ⟨trivial, trivial, a23850, a23849, trivial⟩

theorem a23852 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23853 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23853 ⟨trivial, a23852, trivial⟩

theorem a23854 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23855 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0596.g23855 ⟨trivial, trivial, trivial, trivial, trivial, a23854, trivial⟩

theorem a23856 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0596.g23856 ⟨a23855, a23853, trivial, trivial, trivial, trivial, a23851, trivial⟩

theorem a23857 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block0596.g23857 ⟨a23856, trivial, a23847, a23845, trivial, trivial⟩

theorem a23858 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0596.g23858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23859 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0596.g23859 ⟨a23858, trivial, trivial, trivial, trivial⟩

theorem a23860 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23860 ⟨trivial, a23859, trivial⟩

theorem a23861 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0596.g23861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23862 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0596.g23862 ⟨trivial, trivial, trivial⟩

theorem a23863 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0596.g23863 ⟨trivial, a23862, trivial, trivial, trivial, trivial, a23861, trivial⟩

theorem a23864 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0596.g23864 ⟨a23863, a23860, trivial, trivial, trivial, trivial⟩

theorem a23865 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23865 ⟨trivial, a23864, trivial⟩

theorem a23866 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0596.g23866 ⟨trivial, trivial, trivial, trivial⟩

theorem a23867 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0596.g23867 ⟨a23866, a23865, trivial⟩

theorem a23868 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0596.g23868 ⟨trivial, trivial, trivial, trivial⟩

theorem a23869 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23870 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0596.g23870 ⟨trivial, trivial, trivial⟩

theorem a23871 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0596.g23871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23872 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0596.g23872 ⟨a23871, trivial, a23870, trivial⟩

theorem a23873 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23873 ⟨trivial, a23872, trivial⟩

theorem a23874 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0596.g23874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23875 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0596.g23875 ⟨trivial, trivial, a23874, trivial, trivial⟩

theorem a23876 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0596.g23876 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23877 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0596.g23877 ⟨trivial, a23876, trivial⟩

theorem a23878 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0596.g23878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23879 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0596.g23879 ⟨a23878, a23877, trivial, trivial, trivial, trivial, trivial, a23875, trivial⟩

theorem a23880 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0597.g23880 ⟨a23879, a23873, a23869, a23868, trivial, trivial⟩

theorem a23881 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23881 ⟨trivial, a23880, trivial⟩

theorem a23882 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0597.g23882 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23883 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23884 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23884 ⟨trivial, a23883, trivial⟩

theorem a23885 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0597.g23885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23886 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 11 Block0597.g23886 ⟨a23885, a23884, trivial, a23882, trivial, trivial, trivial⟩

theorem a23887 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0597.g23887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23888 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23888 ⟨trivial, a23887, trivial⟩

theorem a23889 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23889 ⟨trivial, a23888, trivial⟩

theorem a23890 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23891 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23891 ⟨trivial, a23890, trivial⟩

theorem a23892 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0597.g23892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23893 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0597.g23893 ⟨a23892, a23891, trivial, trivial, trivial, trivial, trivial⟩

theorem a23894 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23894 ⟨trivial, a23893, trivial⟩

theorem a23895 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0597.g23895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23896 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0597.g23896 ⟨trivial, trivial, trivial, trivial, trivial, a23895, trivial⟩

theorem a23897 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0597.g23897 ⟨a23896, a23894, a23889, trivial, trivial, trivial, a23886, trivial⟩

theorem a23898 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0597.g23898 ⟨a23897, a23881, a23867, trivial, trivial, trivial, a23857, trivial⟩

theorem a23899 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0597.g23899 ⟨a23898, a23843, a23786, trivial, trivial⟩

theorem a23900 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23901 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23901 ⟨trivial, a23900, trivial⟩

theorem a23902 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23902 ⟨trivial, a23901, trivial⟩

theorem a23903 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0597.g23903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23904 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0597.g23904 ⟨a23903, trivial, trivial, trivial, trivial⟩

theorem a23905 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0597.g23905 ⟨a23904, trivial⟩

theorem a23906 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0597.g23906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23907 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0597.g23907 ⟨a23906, a23905, a23902, trivial, trivial⟩

theorem a23908 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23908 ⟨trivial, a23907, trivial⟩

theorem a23909 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0597.g23909 ⟨a23908, a23899, trivial⟩

theorem a23910 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23911 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23912 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23912 ⟨trivial, a23911, trivial⟩

theorem a23913 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0597.g23913 ⟨trivial, a23912, trivial, a23910, trivial⟩

theorem a23914 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0597.g23914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23915 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0597.g23915 ⟨trivial, a23914, trivial⟩

theorem a23916 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0597.g23916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23917 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0597.g23917 ⟨a23916, a23915, trivial, a23913, trivial⟩

theorem a23918 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0597.g23918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23919 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0597.g23919 ⟨a23918, trivial, trivial, trivial, trivial⟩

theorem a23920 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0598.g23920 ⟨trivial, trivial, trivial, trivial⟩

theorem a23921 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0598.g23921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23922 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0598.g23922 ⟨a23921, a23920, trivial, trivial, trivial⟩

theorem a23923 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0598.g23923 ⟨trivial, a23922, trivial⟩

theorem a23924 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0598.g23924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23925 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0598.g23925 ⟨a23924, a23923, trivial, a23919, trivial⟩

theorem a23926 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23927 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0598.g23927 ⟨trivial, trivial, a23926, trivial⟩

theorem a23928 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0598.g23928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23929 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0598.g23929 ⟨trivial, trivial, a23928, trivial, trivial⟩

theorem a23930 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23931 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0598.g23931 ⟨trivial, trivial, a23930, trivial⟩

theorem a23932 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0598.g23932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23933 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0598.g23933 ⟨trivial, trivial, a23932, a23931, trivial⟩

theorem a23934 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23935 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0598.g23935 ⟨trivial, trivial, trivial, trivial⟩

theorem a23936 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0598.g23936 ⟨trivial, a23935, trivial⟩

theorem a23937 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0598.g23937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23938 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0598.g23938 ⟨a23937, a23936, trivial, a23934, trivial, trivial, trivial, a23933, trivial⟩

theorem a23939 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0598.g23939 ⟨a23938, a23929, a23927, trivial, trivial⟩

theorem a23940 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0598.g23940 ⟨trivial, trivial, trivial⟩

theorem a23941 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0598.g23941 ⟨a23940, a23939, trivial⟩

theorem a23942 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0598.g23942 ⟨trivial, trivial, trivial, trivial⟩

theorem a23943 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23944 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0598.g23944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23945 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block0598.g23945 ⟨a23944, trivial, a23943, a23942, trivial, trivial⟩

theorem a23946 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0598.g23946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23947 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0598.g23947 ⟨trivial, trivial, trivial, a23946, trivial⟩

theorem a23948 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23949 : GoodAt (mkPar 10 4) tab10 [2, 5, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0598.g23949 ⟨trivial, a23948, trivial⟩

theorem a23950 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0598.g23950 ⟨trivial, a23949, trivial, trivial, trivial⟩

theorem a23951 : GoodAt (mkPar 10 4) tab10 [1, 0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0598.g23951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23952 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23953 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0598.g23953 ⟨trivial, trivial, trivial, trivial⟩

theorem a23954 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0598.g23954 ⟨trivial, a23953, trivial⟩

theorem a23955 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0598.g23955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23956 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0598.g23956 ⟨a23955, a23954, a23952, a23951, trivial, trivial⟩

theorem a23957 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0598.g23957 ⟨trivial, a23956, trivial⟩

theorem a23958 : GoodAt (mkPar 10 4) tab10 [0, 8, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23959 : GoodAt (mkPar 10 4) tab10 [0, 7, 8, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0598.g23959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23960 : GoodAt (mkPar 10 4) tab10 [7, 8, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0599.g23960 ⟨a23959, trivial⟩

theorem a23961 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0599.g23961 ⟨a23960, trivial, trivial, trivial, trivial, trivial, trivial, a23958, trivial⟩

theorem a23962 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block0599.g23962 ⟨a23961, a23957, trivial, a23950, a23947, trivial, trivial, trivial, a23945, trivial⟩

theorem a23963 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0599.g23963 ⟨a23962, a23941, a23925, a23917, trivial, trivial⟩

theorem a23964 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0599.g23964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23965 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0599.g23965 ⟨a23964, trivial, trivial, trivial, trivial⟩

theorem a23966 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0599.g23966 ⟨trivial, a23965, trivial⟩

theorem a23967 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0599.g23967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23968 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0599.g23968 ⟨a23967, a23966, trivial, trivial, trivial⟩

theorem a23969 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0599.g23969 ⟨trivial, trivial, trivial, trivial⟩

theorem a23970 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0599.g23970 ⟨a23969, trivial, a23968, trivial⟩

theorem a23971 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23972 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0599.g23972 ⟨trivial, trivial, a23971, trivial⟩

theorem a23973 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23974 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0599.g23974 ⟨trivial, a23973, trivial⟩

theorem a23975 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0599.g23975 ⟨trivial, a23974, a23972, trivial⟩

theorem a23976 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0599.g23976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23977 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0599.g23977 ⟨a23976, trivial, trivial, trivial, trivial⟩

theorem a23978 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0599.g23978 ⟨trivial, trivial, a23977, trivial⟩

theorem a23979 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0599.g23979 ⟨trivial, trivial, trivial, trivial⟩

theorem a23980 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0599.g23980 ⟨trivial, trivial, trivial, trivial⟩

theorem a23981 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0599.g23981 ⟨trivial, trivial, a23980, trivial, trivial⟩

theorem a23982 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0599.g23982 ⟨trivial, trivial, trivial, trivial⟩

theorem a23983 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23984 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0599.g23984 ⟨trivial, trivial, a23983, a23982, trivial⟩

theorem a23985 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23986 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23987 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0599.g23987 ⟨trivial, a23986, trivial⟩

theorem a23988 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0599.g23988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23989 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0599.g23989 ⟨a23988, a23987, trivial, a23985, trivial, trivial, trivial, a23984, trivial⟩

theorem a23990 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block0599.g23990 ⟨a23989, trivial, a23981, a23979, trivial, trivial⟩

theorem a23991 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0599.g23991 ⟨trivial, a23990, trivial⟩

theorem a23992 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0599.g23992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23993 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0599.g23993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23994 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 27 Block0599.g23994 ⟨a23993, trivial, trivial, a23992, trivial, trivial, trivial⟩

theorem a23995 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0599.g23995 ⟨trivial, trivial, trivial, trivial⟩

theorem a23996 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0599.g23996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23997 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0599.g23997 ⟨trivial, a23996, trivial⟩

theorem a23998 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0599.g23998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23999 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0599.g23999 ⟨a23998, a23997, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
