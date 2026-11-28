module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2396
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2397
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2398
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2399
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0598

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95840 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2396.g95840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95841 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2396.g95841 ⟨a95840, trivial, trivial, trivial, trivial, a95839, trivial⟩

theorem a95842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2396.g95842 ⟨a95841, a95838, trivial⟩

theorem a95843 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2396.g95843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95844 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95844 ⟨trivial, a95843, trivial⟩

theorem a95845 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2396.g95845 ⟨trivial, trivial, a95844, trivial⟩

theorem a95846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2396.g95846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95847 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2396.g95847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95848 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2396.g95848 ⟨a95847, a95846, trivial⟩

theorem a95849 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95849 ⟨trivial, a95848, trivial⟩

theorem a95850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2396.g95850 ⟨trivial, a95849, a95845, trivial⟩

theorem a95851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2396.g95851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95852 ⟨trivial, a95851, trivial⟩

theorem a95853 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95853 ⟨trivial, trivial, trivial, trivial⟩

theorem a95854 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95854 ⟨trivial, trivial, trivial, trivial⟩

theorem a95855 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95855 ⟨trivial, a95854, trivial⟩

theorem a95856 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2396.g95856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95857 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2396.g95857 ⟨a95856, a95855, trivial, trivial, trivial, trivial, a95853, trivial⟩

theorem a95858 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2396.g95858 ⟨a95857, a95852, trivial, trivial⟩

theorem a95859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95859 ⟨trivial, trivial, trivial, trivial⟩

theorem a95860 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95860 ⟨trivial, a95859, trivial⟩

theorem a95861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2396.g95861 ⟨trivial, a95860, trivial, trivial, trivial⟩

theorem a95862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95862 ⟨trivial, trivial, trivial, trivial⟩

theorem a95863 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95863 ⟨trivial, a95862, trivial⟩

theorem a95864 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2396.g95864 ⟨trivial, a95863, trivial, trivial, trivial⟩

theorem a95865 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95865 ⟨trivial, a95864, trivial⟩

theorem a95866 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2396.g95866 ⟨trivial, a95865, trivial, trivial, trivial, a95861, trivial⟩

theorem a95867 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2396.g95867 ⟨a95866, a95858, trivial⟩

theorem a95868 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95868 ⟨trivial, a95867, trivial⟩

theorem a95869 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95869 ⟨trivial, trivial, trivial, trivial⟩

theorem a95870 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2396.g95870 ⟨trivial, trivial, a95869, trivial⟩

theorem a95871 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95871 ⟨trivial, trivial, trivial, trivial⟩

theorem a95872 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95872 ⟨trivial, trivial, trivial, trivial⟩

theorem a95873 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2396.g95873 ⟨trivial, trivial, a95872, trivial⟩

theorem a95874 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95874 ⟨trivial, trivial, trivial, trivial⟩

theorem a95875 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95875 ⟨trivial, a95874, trivial⟩

theorem a95876 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2396.g95876 ⟨trivial, a95875, a95873, trivial⟩

theorem a95877 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2396.g95877 ⟨trivial, trivial, trivial, trivial⟩

theorem a95878 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2396.g95878 ⟨trivial, a95877, trivial⟩

theorem a95879 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2396.g95879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95880 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2397.g95880 ⟨a95879, a95878, trivial, trivial, trivial⟩

theorem a95881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2397.g95881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95882 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95882 ⟨trivial, a95881, trivial⟩

theorem a95883 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2397.g95883 ⟨trivial, a95882, a95880, trivial⟩

theorem a95884 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95884 ⟨trivial, a95883, trivial⟩

theorem a95885 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95885 ⟨trivial, trivial, trivial, trivial⟩

theorem a95886 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2397.g95886 ⟨a95885, trivial⟩

theorem a95887 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2397.g95887 ⟨a95886, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95888 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2397.g95888 ⟨a95887, a95884, trivial, a95876, a95871, trivial, trivial, a95870, trivial⟩

theorem a95889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2397.g95889 ⟨a95888, a95868, a95850, trivial, trivial, a95842, trivial⟩

theorem a95890 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2397.g95890 ⟨a95889, trivial, trivial⟩

theorem a95891 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95891 ⟨trivial, trivial, trivial, trivial⟩

theorem a95892 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2397.g95892 ⟨trivial, trivial, trivial, trivial, trivial, a95891, trivial⟩

theorem a95893 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2397.g95893 ⟨a95892, trivial, trivial, trivial⟩

theorem a95894 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2397.g95894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2397.g95895 ⟨a95894, trivial, a95893, trivial⟩

theorem a95896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95896 ⟨trivial, trivial, trivial, trivial⟩

theorem a95897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95897 ⟨trivial, a95896, trivial⟩

theorem a95898 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2397.g95898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2397.g95899 ⟨a95898, a95897, trivial, trivial, trivial⟩

theorem a95900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2397.g95900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2397.g95901 ⟨trivial, trivial, trivial, trivial, trivial, a95900, trivial⟩

theorem a95902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2397.g95902 ⟨a95901, a95899, trivial⟩

theorem a95903 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95903 ⟨trivial, a95902, trivial⟩

theorem a95904 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95904 ⟨trivial, a95903, trivial⟩

theorem a95905 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95905 ⟨trivial, a95904, trivial⟩

theorem a95906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2397.g95906 ⟨trivial, trivial, trivial⟩

theorem a95907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95907 ⟨trivial, trivial, trivial, trivial⟩

theorem a95908 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95908 ⟨trivial, trivial, trivial, trivial⟩

theorem a95909 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95909 ⟨trivial, a95908, trivial⟩

theorem a95910 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2397.g95910 ⟨trivial, a95909, trivial, trivial, trivial, trivial, a95907, trivial⟩

theorem a95911 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2397.g95911 ⟨a95910, a95906, trivial, trivial⟩

theorem a95912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2397.g95912 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95913 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2397.g95913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95914 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95914 ⟨trivial, a95913, trivial⟩

theorem a95915 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2397.g95915 ⟨trivial, a95914, trivial, trivial, trivial, a95912, trivial⟩

theorem a95916 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2397.g95916 ⟨a95915, a95911, trivial⟩

theorem a95917 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95917 ⟨trivial, a95916, trivial⟩

theorem a95918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2397.g95918 ⟨trivial, trivial, trivial, trivial⟩

theorem a95919 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2397.g95919 ⟨trivial, a95918, trivial⟩

theorem a95920 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2398.g95920 ⟨trivial, a95919, trivial, trivial, trivial⟩

theorem a95921 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2398.g95921 ⟨trivial, trivial, trivial, a95920, trivial⟩

theorem a95922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2398.g95922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2398.g95923 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95924 ⟨trivial, a95923, trivial⟩

theorem a95925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2398.g95925 ⟨trivial, a95924, a95922, trivial⟩

theorem a95926 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95926 ⟨trivial, a95925, trivial⟩

theorem a95927 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95927 ⟨trivial, a95926, trivial⟩

theorem a95928 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95928 ⟨trivial, a95927, trivial⟩

theorem a95929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2398.g95929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95930 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95930 ⟨trivial, a95929, trivial⟩

theorem a95931 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95931 ⟨trivial, a95930, trivial⟩

theorem a95932 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95932 ⟨trivial, a95931, trivial⟩

theorem a95933 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2398.g95933 ⟨trivial, trivial, trivial, trivial⟩

theorem a95934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95934 ⟨trivial, a95933, trivial⟩

theorem a95935 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2398.g95935 ⟨trivial, a95934, trivial, trivial, trivial⟩

theorem a95936 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2398.g95936 ⟨trivial, trivial, a95935, trivial⟩

theorem a95937 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95937 ⟨trivial, a95936, trivial⟩

theorem a95938 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2398.g95938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95939 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2398.g95939 ⟨a95938, a95937, a95932, a95928, trivial, trivial, trivial, trivial, a95921, trivial⟩

theorem a95940 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2398.g95940 ⟨a95939, a95917, a95905, trivial, trivial, a95895, trivial⟩

theorem a95941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2398.g95941 ⟨a95940, trivial, trivial⟩

theorem a95942 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2398.g95942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95943 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2398.g95943 ⟨a95942, trivial, trivial⟩

theorem a95944 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95944 ⟨trivial, a95943, trivial⟩

theorem a95945 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2398.g95945 ⟨a95944, a95941, trivial⟩

theorem a95946 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2398.g95946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2398.g95947 ⟨a95946, trivial, trivial, trivial⟩

theorem a95948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95948 ⟨trivial, a95947, trivial⟩

theorem a95949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2398.g95949 ⟨trivial, trivial, trivial, trivial⟩

theorem a95950 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2398.g95950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95951 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2398.g95951 ⟨a95950, trivial, trivial, trivial, trivial, a95949, trivial⟩

theorem a95952 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2398.g95952 ⟨a95951, a95948, trivial, trivial⟩

theorem a95953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2398.g95953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95954 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2398.g95954 ⟨trivial, trivial, trivial, trivial, trivial, a95953, trivial⟩

theorem a95955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2398.g95955 ⟨a95954, a95952, trivial⟩

theorem a95956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2398.g95956 ⟨trivial, a95955, trivial⟩

theorem a95957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2398.g95957 ⟨trivial, trivial, trivial, trivial⟩

theorem a95958 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2398.g95958 ⟨trivial, trivial, trivial, trivial⟩

theorem a95959 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2398.g95959 ⟨trivial, trivial, trivial, trivial⟩

theorem a95960 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2399.g95960 ⟨trivial, trivial, a95959, trivial⟩

theorem a95961 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95961 ⟨trivial, a95960, trivial⟩

theorem a95962 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2399.g95962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95963 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 54 Block2399.g95963 ⟨a95962, a95961, trivial, trivial, a95958, trivial, trivial, a95957, trivial⟩

theorem a95964 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2399.g95964 ⟨a95963, a95956, trivial, trivial⟩

theorem a95965 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2399.g95965 ⟨trivial, trivial, trivial⟩

theorem a95966 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2399.g95966 ⟨trivial, trivial, trivial, trivial⟩

theorem a95967 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2399.g95967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95966, trivial⟩

theorem a95968 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2399.g95968 ⟨a95967, a95965, trivial, trivial⟩

theorem a95969 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2399.g95969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95970 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2399.g95970 ⟨trivial, trivial, trivial, trivial, trivial, a95969, trivial⟩

theorem a95971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2399.g95971 ⟨a95970, a95968, trivial⟩

theorem a95972 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95972 ⟨trivial, a95971, trivial⟩

theorem a95973 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2399.g95973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95974 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2399.g95974 ⟨trivial, trivial, a95973, trivial⟩

theorem a95975 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95975 ⟨trivial, a95974, trivial⟩

theorem a95976 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2399.g95976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95977 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2399.g95977 ⟨a95976, a95975, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95978 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2399.g95978 ⟨a95977, a95972, trivial, trivial⟩

theorem a95979 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95979 ⟨trivial, a95978, trivial⟩

theorem a95980 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2399.g95980 ⟨trivial, trivial, trivial, trivial⟩

theorem a95981 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2399.g95981 ⟨trivial, trivial, a95980, trivial⟩

theorem a95982 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95982 ⟨trivial, a95981, trivial⟩

theorem a95983 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2399.g95983 ⟨trivial, a95982, trivial, trivial, trivial⟩

theorem a95984 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2399.g95984 ⟨trivial, trivial, trivial, trivial⟩

theorem a95985 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2399.g95985 ⟨trivial, trivial, trivial, trivial⟩

theorem a95986 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2399.g95986 ⟨trivial, trivial, a95985, trivial⟩

theorem a95987 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95987 ⟨trivial, a95986, trivial⟩

theorem a95988 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2399.g95988 ⟨trivial, a95987, trivial, trivial, trivial⟩

theorem a95989 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95989 ⟨trivial, a95988, trivial⟩

theorem a95990 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2399.g95990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95991 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2399.g95991 ⟨a95990, a95989, trivial, a95984, trivial, trivial, trivial, a95983, trivial⟩

theorem a95992 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2399.g95992 ⟨a95991, a95979, trivial, trivial, trivial, a95964, trivial⟩

theorem a95993 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2399.g95993 ⟨a95992, a95945, a95890, trivial⟩

theorem a95994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2399.g95994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2399.g95995 ⟨a95994, trivial, trivial⟩

theorem a95996 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2399.g95996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2399.g95997 ⟨a95996, trivial, trivial⟩

theorem a95998 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2399.g95998 ⟨trivial, a95997, trivial⟩

theorem a95999 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2399.g95999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
