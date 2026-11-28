module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2496
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2497
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2498
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2499
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0623

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2496.g99840 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99841 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2496.g99841 ⟨trivial, trivial, a99840, trivial⟩

theorem a99842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99842 ⟨trivial, a99841, trivial⟩

theorem a99843 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99843 ⟨trivial, a99842, trivial⟩

theorem a99844 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2496.g99844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99845 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2496.g99845 ⟨a99844, a99843, a99839, trivial⟩

theorem a99846 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99846 ⟨trivial, a99845, trivial⟩

theorem a99847 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99847 ⟨trivial, trivial, trivial, trivial⟩

theorem a99848 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2496.g99848 ⟨a99847, trivial⟩

theorem a99849 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2496.g99849 ⟨a99848, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99850 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2496.g99850 ⟨a99849, a99846, trivial, a99836, trivial, trivial, trivial, a99835, trivial⟩

theorem a99851 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2496.g99851 ⟨a99850, a99831, a99786, a99779, trivial⟩

theorem a99852 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2496.g99852 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99853 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99853 ⟨trivial, trivial, trivial, trivial⟩

theorem a99854 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99854 ⟨trivial, trivial, trivial, trivial⟩

theorem a99855 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2496.g99855 ⟨trivial, trivial, a99854, trivial⟩

theorem a99856 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99856 ⟨trivial, trivial, trivial, trivial⟩

theorem a99857 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99857 ⟨trivial, a99856, trivial⟩

theorem a99858 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2496.g99858 ⟨trivial, a99857, a99855, a99853, trivial⟩

theorem a99859 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2496.g99859 ⟨trivial, trivial, trivial⟩

theorem a99860 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2496.g99860 ⟨trivial, trivial, trivial⟩

theorem a99861 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99861 ⟨trivial, a99860, trivial⟩

theorem a99862 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2496.g99862 ⟨a99861, trivial⟩

theorem a99863 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2496.g99863 ⟨trivial, a99862, trivial, trivial⟩

theorem a99864 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2496.g99864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99865 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2496.g99865 ⟨a99864, a99863, a99859, trivial⟩

theorem a99866 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2496.g99866 ⟨trivial, trivial, a99865, trivial⟩

theorem a99867 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2496.g99867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2496.g99868 ⟨a99867, trivial, trivial⟩

theorem a99869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99869 ⟨trivial, trivial, trivial, trivial⟩

theorem a99870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2496.g99870 ⟨a99869, a99868, trivial⟩

theorem a99871 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99871 ⟨trivial, trivial, trivial, trivial⟩

theorem a99872 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2496.g99872 ⟨trivial, trivial, a99871, trivial, trivial⟩

theorem a99873 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2496.g99873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99874 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 23 Block2496.g99874 ⟨a99873, trivial, a99872, trivial, trivial, trivial, trivial⟩

theorem a99875 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2496.g99875 ⟨a99874, a99870, trivial⟩

theorem a99876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2496.g99876 ⟨trivial, trivial, trivial, trivial⟩

theorem a99877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99877 ⟨trivial, a99876, trivial⟩

theorem a99878 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2496.g99878 ⟨trivial, a99877, trivial⟩

theorem a99879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2496.g99879 ⟨trivial, trivial, trivial⟩

theorem a99880 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2497.g99880 ⟨trivial, a99879, trivial, trivial⟩

theorem a99881 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99881 ⟨trivial, a99880, trivial⟩

theorem a99882 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99882 ⟨trivial, a99881, trivial⟩

theorem a99883 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99883 ⟨trivial, a99882, trivial⟩

theorem a99884 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2497.g99884 ⟨trivial, a99883, a99878, trivial⟩

theorem a99885 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2497.g99885 ⟨trivial, trivial, trivial⟩

theorem a99886 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99886 ⟨trivial, a99885, trivial⟩

theorem a99887 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99887 ⟨trivial, a99886, trivial⟩

theorem a99888 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2497.g99888 ⟨trivial, a99887, a99884, trivial, trivial⟩

theorem a99889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99889 ⟨trivial, trivial, trivial, trivial⟩

theorem a99890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99890 ⟨trivial, a99889, trivial⟩

theorem a99891 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99891 ⟨trivial, trivial, trivial, trivial⟩

theorem a99892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2497.g99892 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99893 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2497.g99893 ⟨a99892, trivial⟩

theorem a99894 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99894 ⟨trivial, a99893, trivial⟩

theorem a99895 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2497.g99895 ⟨trivial, a99894, trivial, trivial⟩

theorem a99896 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2497.g99896 ⟨trivial, a99895, a99891, trivial, trivial, trivial⟩

theorem a99897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2497.g99897 ⟨a99896, a99890, trivial, trivial⟩

theorem a99898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2497.g99898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99899 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2497.g99899 ⟨a99898, a99897, trivial⟩

theorem a99900 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99900 ⟨trivial, trivial, trivial, trivial⟩

theorem a99901 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2497.g99901 ⟨trivial, trivial, a99900, trivial⟩

theorem a99902 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2497.g99902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99903 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2497.g99903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99904 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2497.g99904 ⟨a99903, trivial, a99902, trivial, trivial, a99901, trivial⟩

theorem a99905 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2497.g99905 ⟨a99904, a99899, trivial⟩

theorem a99906 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99906 ⟨trivial, a99905, trivial⟩

theorem a99907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99907 ⟨trivial, trivial, trivial, trivial⟩

theorem a99908 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99908 ⟨trivial, a99907, trivial⟩

theorem a99909 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2497.g99909 ⟨trivial, trivial, a99908, trivial⟩

theorem a99910 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99910 ⟨trivial, trivial, trivial, trivial⟩

theorem a99911 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99911 ⟨trivial, a99910, trivial⟩

theorem a99912 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2497.g99912 ⟨trivial, a99911, trivial, trivial⟩

theorem a99913 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2497.g99913 ⟨trivial, trivial, a99912, trivial, trivial⟩

theorem a99914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99914 ⟨trivial, trivial, trivial, trivial⟩

theorem a99915 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99915 ⟨trivial, a99914, trivial⟩

theorem a99916 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99916 ⟨trivial, a99915, trivial⟩

theorem a99917 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2497.g99917 ⟨trivial, a99916, trivial⟩

theorem a99918 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2497.g99918 ⟨trivial, a99917, trivial, trivial⟩

theorem a99919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2497.g99919 ⟨trivial, trivial, trivial, trivial⟩

theorem a99920 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99920 ⟨trivial, a99919, trivial⟩

theorem a99921 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2498.g99921 ⟨trivial, trivial, a99920, trivial⟩

theorem a99922 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99922 ⟨trivial, a99921, trivial⟩

theorem a99923 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2498.g99923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99924 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2498.g99924 ⟨a99923, a99922, a99918, a99913, trivial, trivial, trivial, a99909, trivial⟩

theorem a99925 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2498.g99925 ⟨a99924, a99906, a99888, a99875, trivial⟩

theorem a99926 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2498.g99926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99927 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99927 ⟨trivial, a99926, trivial⟩

theorem a99928 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2498.g99928 ⟨a99927, a99925, trivial⟩

theorem a99929 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2498.g99929 ⟨trivial, trivial, trivial⟩

theorem a99930 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99930 ⟨trivial, a99929, trivial⟩

theorem a99931 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2498.g99931 ⟨trivial, a99930, trivial, trivial, trivial⟩

theorem a99932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2498.g99932 ⟨trivial, trivial, trivial, trivial⟩

theorem a99933 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99933 ⟨trivial, a99932, trivial⟩

theorem a99934 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99934 ⟨trivial, a99933, trivial⟩

theorem a99935 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99935 ⟨trivial, a99934, trivial⟩

theorem a99936 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2498.g99936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99937 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2498.g99937 ⟨a99936, a99935, a99931, trivial, trivial, trivial⟩

theorem a99938 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2498.g99938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99939 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2498.g99939 ⟨trivial, trivial, trivial, trivial⟩

theorem a99940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99940 ⟨trivial, a99939, trivial⟩

theorem a99941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99941 ⟨trivial, a99940, trivial⟩

theorem a99942 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2498.g99942 ⟨trivial, a99941, trivial, trivial⟩

theorem a99943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2498.g99943 ⟨trivial, trivial, trivial, trivial⟩

theorem a99944 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99944 ⟨trivial, a99943, trivial⟩

theorem a99945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2498.g99945 ⟨trivial, trivial, trivial⟩

theorem a99946 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99946 ⟨trivial, a99945, trivial⟩

theorem a99947 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2498.g99947 ⟨trivial, a99946, a99944, trivial⟩

theorem a99948 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99948 ⟨trivial, a99947, trivial⟩

theorem a99949 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2498.g99949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99950 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2498.g99950 ⟨a99949, a99948, trivial, trivial, a99942, trivial⟩

theorem a99951 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99951 ⟨trivial, a99950, trivial⟩

theorem a99952 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2498.g99952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99953 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2498.g99953 ⟨a99952, trivial⟩

theorem a99954 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 511 Block2498.g99954 ⟨a99953, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99955 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2498.g99955 ⟨a99954, a99951, trivial, a99938, trivial, trivial, trivial, trivial, a99937, trivial⟩

theorem a99956 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2498.g99956 ⟨a99955, a99928, a99866, a99858, a99852, a99851, trivial⟩

theorem a99957 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2498.g99957 ⟨trivial, trivial, trivial⟩

theorem a99958 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99958 ⟨trivial, a99957, trivial⟩

theorem a99959 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2498.g99959 ⟨trivial, a99958, trivial⟩

theorem a99960 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2499.g99960 ⟨trivial, a99959, trivial, trivial, trivial⟩

theorem a99961 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2499.g99961 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99962 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99962 ⟨trivial, a99961, trivial⟩

theorem a99963 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2499.g99963 ⟨trivial, a99962, trivial, trivial, trivial, a99960, trivial⟩

theorem a99964 : GoodAt (mkPar 12 5) tab12 [1, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99964 ⟨trivial, a99963, trivial⟩

theorem a99965 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2499.g99965 ⟨a99964, a99956, trivial⟩

theorem a99966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2499.g99966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99967 ⟨trivial, trivial, a99966, trivial⟩

theorem a99968 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99968 ⟨trivial, a99967, trivial⟩

theorem a99969 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99969 ⟨trivial, a99968, trivial⟩

theorem a99970 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99970 ⟨trivial, a99969, trivial⟩

theorem a99971 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2499.g99971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99972 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2499.g99972 ⟨a99971, a99970, trivial, trivial, trivial⟩

theorem a99973 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2499.g99973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99974 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2499.g99974 ⟨trivial, trivial, trivial, trivial⟩

theorem a99975 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99975 ⟨trivial, trivial, a99974, trivial⟩

theorem a99976 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2499.g99976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2499.g99977 ⟨trivial, trivial, trivial⟩

theorem a99978 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99978 ⟨trivial, a99977, trivial⟩

theorem a99979 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99979 ⟨trivial, a99978, trivial⟩

theorem a99980 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2499.g99980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99981 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2499.g99981 ⟨a99980, a99979, a99976, trivial, trivial⟩

theorem a99982 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99982 ⟨trivial, a99981, trivial⟩

theorem a99983 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2499.g99983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99984 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2499.g99984 ⟨a99983, a99982, a99975, a99973, trivial, trivial, a99972, trivial⟩

theorem a99985 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2499.g99985 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99986 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99986 ⟨trivial, trivial, a99985, trivial⟩

theorem a99987 : GoodAt (mkPar 12 5) tab12 [0, 2, 7, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2499.g99987 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99988 : GoodAt (mkPar 12 5) tab12 [2, 7, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99988 ⟨trivial, a99987, trivial⟩

theorem a99989 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2499.g99989 ⟨trivial, a99988, a99986, trivial, trivial⟩

theorem a99990 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2499.g99990 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99991 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2499.g99991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99992 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99992 ⟨trivial, a99991, trivial⟩

theorem a99993 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2499.g99993 ⟨trivial, a99992, trivial, trivial, trivial, a99990, trivial⟩

theorem a99994 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99994 ⟨trivial, trivial, a99993, trivial⟩

theorem a99995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2499.g99995 ⟨trivial, trivial, trivial⟩

theorem a99996 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99996 ⟨trivial, trivial, a99995, trivial⟩

theorem a99997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2499.g99997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2499.g99998 ⟨trivial, trivial, a99997, trivial⟩

theorem a99999 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2499.g99999 ⟨trivial, a99998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
