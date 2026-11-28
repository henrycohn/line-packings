module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1296
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1297
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1298
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1299
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0322
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0323

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51840 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1296.g51840 ⟨trivial, trivial, a51839, trivial⟩

theorem a51841 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51841 ⟨trivial, a51840, trivial⟩

theorem a51842 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1296.g51842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51843 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51843 ⟨trivial, a51842, trivial⟩

theorem a51844 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1296.g51844 ⟨trivial, a51843, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51845 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1296.g51845 ⟨a51844, a51841, trivial, a51838, trivial⟩

theorem a51846 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51846 ⟨trivial, a51845, trivial⟩

theorem a51847 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1296.g51847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1296.g51848 ⟨trivial, trivial, trivial, trivial⟩

theorem a51849 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1296.g51849 ⟨a51848, trivial⟩

theorem a51850 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1296.g51850 ⟨trivial, trivial, a51849, trivial⟩

theorem a51851 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1296.g51851 ⟨trivial, trivial, trivial, trivial⟩

theorem a51852 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1296.g51852 ⟨a51851, trivial⟩

theorem a51853 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1296.g51853 ⟨trivial, a51852, trivial, trivial⟩

theorem a51854 : GoodAt (mkPar 12 5) tab12 [5, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 12 Block1296.g51854 ⟨trivial, trivial, a51853, a51850, trivial⟩

theorem a51855 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1296.g51855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1296.g51856 ⟨trivial, trivial, trivial, trivial⟩

theorem a51857 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51857 ⟨trivial, a51856, trivial⟩

theorem a51858 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1296.g51858 ⟨trivial, a51857, trivial, trivial, trivial⟩

theorem a51859 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51859 ⟨trivial, a51858, trivial⟩

theorem a51860 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1296.g51860 ⟨trivial, a51859, a51855, trivial⟩

theorem a51861 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1296.g51861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51862 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51862 ⟨trivial, a51861, trivial⟩

theorem a51863 : GoodAt (mkPar 12 5) tab12 [7, 9, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1296.g51863 ⟨trivial, trivial, trivial⟩

theorem a51864 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1296.g51864 ⟨trivial, a51863, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51865 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 94 Block1296.g51865 ⟨a51864, a51862, a51860, trivial, a51854, trivial, trivial, trivial, trivial, a51847, trivial⟩

theorem a51866 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block1296.g51866 ⟨a51865, a51846, a51837, trivial, a51823, trivial, trivial, trivial, a51821, trivial⟩

theorem a51867 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1296.g51867 ⟨a51866, a51812, a51771, trivial, trivial, a51736, trivial⟩

theorem a51868 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1296.g51868 ⟨a51867, a51708, a51606, trivial⟩

theorem a51869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1296.g51869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51870 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1296.g51870 ⟨a51869, trivial, trivial⟩

theorem a51871 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1296.g51871 ⟨trivial, trivial, trivial⟩

theorem a51872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51872 ⟨trivial, a51871, trivial⟩

theorem a51873 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1296.g51873 ⟨a51872, trivial⟩

theorem a51874 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1296.g51874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51875 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1296.g51875 ⟨a51874, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51876 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1296.g51876 ⟨a51875, a51873, a51870, trivial⟩

theorem a51877 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1296.g51877 ⟨trivial, a51876, trivial⟩

theorem a51878 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1296.g51878 ⟨a51877, a51868, trivial⟩

theorem a51879 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1296.g51879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1297.g51880 ⟨a51879, trivial, trivial⟩

theorem a51881 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1297.g51881 ⟨a51880, trivial, trivial⟩

theorem a51882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1297.g51882 ⟨trivial, trivial, trivial, trivial⟩

theorem a51883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51883 ⟨trivial, a51882, trivial⟩

theorem a51884 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51884 ⟨trivial, a51883, trivial⟩

theorem a51885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51885 ⟨trivial, a51884, trivial⟩

theorem a51886 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1297.g51886 ⟨trivial, trivial, trivial⟩

theorem a51887 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51887 ⟨trivial, a51886, trivial⟩

theorem a51888 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1297.g51888 ⟨trivial, a51887, trivial, trivial, trivial⟩

theorem a51889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1297.g51889 ⟨trivial, trivial, trivial, trivial⟩

theorem a51890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1297.g51890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51891 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1297.g51891 ⟨a51890, a51889, trivial⟩

theorem a51892 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51892 ⟨trivial, a51891, trivial⟩

theorem a51893 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51893 ⟨trivial, a51892, trivial⟩

theorem a51894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51894 ⟨trivial, a51893, trivial⟩

theorem a51895 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1297.g51895 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51896 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1297.g51896 ⟨trivial, trivial, trivial, trivial⟩

theorem a51897 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51897 ⟨trivial, a51896, trivial⟩

theorem a51898 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1297.g51898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51899 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 55 Block1297.g51899 ⟨a51898, a51897, trivial, trivial, a51895, trivial, trivial, trivial, trivial⟩

theorem a51900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1297.g51900 ⟨a51899, a51894, a51888, trivial, trivial, a51885, trivial⟩

theorem a51901 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1297.g51901 ⟨a51900, a51881, trivial⟩

theorem a51902 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1297.g51902 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1297.g51903 ⟨a51902, trivial, trivial⟩

theorem a51904 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1297.g51904 ⟨a51903, trivial, trivial⟩

theorem a51905 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51905 ⟨trivial, a51904, trivial⟩

theorem a51906 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1297.g51906 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1297.g51907 ⟨a51906, a51905, trivial⟩

theorem a51908 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1297.g51908 ⟨trivial, trivial, trivial⟩

theorem a51909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1297.g51909 ⟨trivial, trivial, trivial, trivial⟩

theorem a51910 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1297.g51910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51911 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1297.g51911 ⟨a51910, trivial, a51909, trivial⟩

theorem a51912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1297.g51912 ⟨a51911, trivial⟩

theorem a51913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51913 ⟨trivial, a51912, trivial⟩

theorem a51914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1297.g51914 ⟨trivial, a51913, trivial, trivial⟩

theorem a51915 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1297.g51915 ⟨a51914, trivial⟩

theorem a51916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51916 ⟨trivial, a51915, trivial⟩

theorem a51917 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1297.g51917 ⟨trivial, a51916, trivial⟩

theorem a51918 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1297.g51918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51919 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1297.g51919 ⟨a51918, trivial, trivial, trivial, trivial, trivial⟩

theorem a51920 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1298.g51920 ⟨a51919, a51917, trivial⟩

theorem a51921 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51921 ⟨trivial, a51920, trivial⟩

theorem a51922 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1298.g51922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51923 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1298.g51923 ⟨a51922, a51921, a51908, a51907, trivial⟩

theorem a51924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1298.g51924 ⟨trivial, trivial, trivial, trivial⟩

theorem a51925 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1298.g51925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51926 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1298.g51926 ⟨a51925, trivial, a51924, trivial⟩

theorem a51927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1298.g51927 ⟨a51926, trivial⟩

theorem a51928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51928 ⟨trivial, a51927, trivial⟩

theorem a51929 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1298.g51929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51930 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1298.g51930 ⟨a51929, a51928, trivial, trivial⟩

theorem a51931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1298.g51931 ⟨a51930, trivial⟩

theorem a51932 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1298.g51932 ⟨trivial, trivial, trivial, trivial⟩

theorem a51933 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1298.g51933 ⟨trivial, a51932, trivial, trivial, trivial, trivial⟩

theorem a51934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1298.g51934 ⟨a51933, trivial, trivial⟩

theorem a51935 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1298.g51935 ⟨a51934, a51931, trivial⟩

theorem a51936 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1298.g51936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1298.g51937 ⟨a51936, trivial, trivial, trivial, trivial⟩

theorem a51938 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1298.g51938 ⟨a51937, a51935, trivial⟩

theorem a51939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1298.g51939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1298.g51940 ⟨a51939, trivial, trivial⟩

theorem a51941 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51941 ⟨trivial, a51940, trivial⟩

theorem a51942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1298.g51942 ⟨trivial, trivial, a51941, trivial⟩

theorem a51943 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1298.g51943 ⟨trivial, trivial, trivial⟩

theorem a51944 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51944 ⟨trivial, a51943, trivial⟩

theorem a51945 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1298.g51945 ⟨trivial, a51944, trivial, trivial, trivial⟩

theorem a51946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1298.g51946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1298.g51947 ⟨a51946, trivial, trivial⟩

theorem a51948 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51948 ⟨trivial, a51947, trivial⟩

theorem a51949 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51949 ⟨trivial, a51948, trivial⟩

theorem a51950 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51950 ⟨trivial, a51949, trivial⟩

theorem a51951 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1298.g51951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51952 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1298.g51952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51953 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 239 Block1298.g51953 ⟨a51952, trivial, trivial, trivial, a51951, trivial, trivial, trivial, trivial, trivial⟩

theorem a51954 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1298.g51954 ⟨a51953, a51950, a51945, trivial, trivial, a51942, trivial⟩

theorem a51955 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1298.g51955 ⟨a51954, a51938, trivial⟩

theorem a51956 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1298.g51956 ⟨trivial, trivial, trivial⟩

theorem a51957 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1298.g51957 ⟨trivial, a51956, trivial⟩

theorem a51958 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1298.g51958 ⟨a51957, a51955, trivial⟩

theorem a51959 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1298.g51959 ⟨trivial, trivial, trivial⟩

theorem a51960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1299.g51960 ⟨trivial, trivial, trivial⟩

theorem a51961 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51961 ⟨trivial, a51960, trivial⟩

theorem a51962 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1299.g51962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51963 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1299.g51963 ⟨a51962, a51961, a51959, trivial⟩

theorem a51964 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1299.g51964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51965 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1299.g51965 ⟨trivial, trivial, trivial, a51964, trivial, trivial⟩

theorem a51966 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1299.g51966 ⟨trivial, trivial, trivial, trivial⟩

theorem a51967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1299.g51967 ⟨trivial, trivial, trivial⟩

theorem a51968 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51968 ⟨trivial, a51967, trivial⟩

theorem a51969 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1299.g51969 ⟨trivial, a51968, trivial, trivial⟩

theorem a51970 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51970 ⟨trivial, a51969, trivial⟩

theorem a51971 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1299.g51971 ⟨trivial, a51970, trivial, a51966, trivial⟩

theorem a51972 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1299.g51972 ⟨trivial, trivial, trivial, trivial⟩

theorem a51973 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1299.g51973 ⟨a51972, trivial⟩

theorem a51974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51974 ⟨trivial, a51973, trivial⟩

theorem a51975 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51975 ⟨trivial, a51974, trivial⟩

theorem a51976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1299.g51976 ⟨trivial, trivial, trivial⟩

theorem a51977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51977 ⟨trivial, a51976, trivial⟩

theorem a51978 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51978 ⟨trivial, a51977, trivial⟩

theorem a51979 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1299.g51979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51980 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1299.g51980 ⟨a51979, a51978, a51975, trivial⟩

theorem a51981 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51981 ⟨trivial, a51980, trivial⟩

theorem a51982 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1299.g51982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51983 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1299.g51983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51984 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1299.g51984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51985 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1299.g51985 ⟨trivial, a51984, trivial⟩

theorem a51986 : GoodAt (mkPar 12 5) tab12 [10, 7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 2047 Block1299.g51986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51987 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 382 Block1299.g51987 ⟨a51986, a51985, trivial, a51983, trivial, trivial, trivial, trivial, trivial, trivial, a51982, trivial⟩

theorem a51988 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block1299.g51988 ⟨a51987, a51981, trivial, a51971, a51965, trivial, trivial, a51963, trivial⟩

theorem a51989 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1299.g51989 ⟨a51988, a51958, a51923, a51901, trivial⟩

theorem a51990 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1299.g51990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51991 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1299.g51991 ⟨a51990, trivial, trivial⟩

theorem a51992 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1299.g51992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1299.g51993 ⟨a51992, trivial, trivial⟩

theorem a51994 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1299.g51994 ⟨trivial, trivial, a51993, trivial⟩

theorem a51995 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1299.g51995 ⟨trivial, trivial, a51994, trivial⟩

theorem a51996 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1299.g51996 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51997 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1299.g51997 ⟨a51996, trivial, trivial⟩

theorem a51998 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1299.g51998 ⟨trivial, trivial, a51997, trivial⟩

theorem a51999 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1299.g51999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
