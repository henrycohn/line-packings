module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1196
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1197
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1198
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1199
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0298

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47840 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1196.g47840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47841 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1196.g47841 ⟨trivial, trivial, a47840, trivial⟩

theorem a47842 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47842 ⟨trivial, a47841, trivial⟩

theorem a47843 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1196.g47843 ⟨trivial, a47842, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47844 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1196.g47844 ⟨a47843, a47839, trivial, trivial, a47831, trivial⟩

theorem a47845 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1196.g47845 ⟨a47844, a47828, trivial⟩

theorem a47846 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1196.g47846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1196.g47847 ⟨trivial, trivial, a47846, trivial⟩

theorem a47848 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1196.g47848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47847, trivial⟩

theorem a47849 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1196.g47849 ⟨a47848, trivial, trivial, trivial⟩

theorem a47850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47850 ⟨trivial, a47849, trivial⟩

theorem a47851 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1196.g47851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47852 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47852 ⟨trivial, a47851, trivial⟩

theorem a47853 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1196.g47853 ⟨trivial, a47852, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47854 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1196.g47854 ⟨a47853, a47850, trivial, trivial, trivial, trivial⟩

theorem a47855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1196.g47855 ⟨a47854, trivial, trivial⟩

theorem a47856 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1196.g47856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1196.g47857 ⟨a47856, trivial, trivial, trivial⟩

theorem a47858 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47858 ⟨trivial, a47857, trivial⟩

theorem a47859 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1196.g47859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47860 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1196.g47860 ⟨a47859, a47858, trivial, trivial⟩

theorem a47861 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47861 ⟨trivial, a47860, trivial⟩

theorem a47862 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1196.g47862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1196.g47863 ⟨a47862, a47861, trivial, trivial, trivial⟩

theorem a47864 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1196.g47864 ⟨a47863, a47855, trivial⟩

theorem a47865 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1196.g47865 ⟨trivial, trivial, trivial⟩

theorem a47866 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1196.g47866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47867 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1196.g47867 ⟨trivial, trivial, a47866, trivial⟩

theorem a47868 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1196.g47868 ⟨trivial, trivial, trivial⟩

theorem a47869 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47869 ⟨trivial, a47868, trivial⟩

theorem a47870 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1196.g47870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47871 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1196.g47871 ⟨a47870, a47869, trivial, trivial, trivial, trivial, a47867, trivial⟩

theorem a47872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1196.g47872 ⟨a47871, a47865, trivial, trivial⟩

theorem a47873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1196.g47873 ⟨trivial, trivial, trivial⟩

theorem a47874 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47874 ⟨trivial, a47873, trivial⟩

theorem a47875 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1196.g47875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47876 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1196.g47876 ⟨a47875, a47874, trivial, trivial, trivial⟩

theorem a47877 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47877 ⟨trivial, a47876, trivial⟩

theorem a47878 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1196.g47878 ⟨trivial, a47877, trivial⟩

theorem a47879 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1196.g47879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1197.g47880 ⟨trivial, trivial, a47879, trivial⟩

theorem a47881 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1197.g47881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47880, trivial⟩

theorem a47882 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1197.g47882 ⟨a47881, trivial, trivial, trivial⟩

theorem a47883 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47883 ⟨trivial, a47882, trivial⟩

theorem a47884 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1197.g47884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47885 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1197.g47885 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47886 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47886 ⟨trivial, a47885, trivial⟩

theorem a47887 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47887 ⟨trivial, a47886, trivial⟩

theorem a47888 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1197.g47888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47889 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47889 ⟨trivial, a47888, trivial⟩

theorem a47890 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1197.g47890 ⟨trivial, a47889, a47887, trivial, trivial, trivial, trivial, a47884, trivial⟩

theorem a47891 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1197.g47891 ⟨a47890, a47883, a47878, trivial, trivial, trivial, a47872, trivial⟩

theorem a47892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1197.g47892 ⟨a47891, trivial, trivial⟩

theorem a47893 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1197.g47893 ⟨trivial, trivial, trivial, trivial⟩

theorem a47894 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1197.g47894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47893, trivial⟩

theorem a47895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1197.g47895 ⟨a47894, trivial, trivial, trivial⟩

theorem a47896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47896 ⟨trivial, a47895, trivial⟩

theorem a47897 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1197.g47897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47898 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47898 ⟨trivial, a47897, trivial⟩

theorem a47899 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1197.g47899 ⟨trivial, a47898, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1197.g47900 ⟨a47899, a47896, trivial, trivial⟩

theorem a47901 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1197.g47901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47902 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1197.g47902 ⟨a47901, trivial, trivial, trivial⟩

theorem a47903 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47903 ⟨trivial, a47902, trivial⟩

theorem a47904 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1197.g47904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47905 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1197.g47905 ⟨a47904, a47903, trivial, trivial⟩

theorem a47906 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47906 ⟨trivial, a47905, trivial⟩

theorem a47907 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1197.g47907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47908 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1197.g47908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a47907, trivial⟩

theorem a47909 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1197.g47909 ⟨a47908, a47906, trivial, trivial, a47900, trivial⟩

theorem a47910 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1197.g47910 ⟨a47909, a47892, trivial⟩

theorem a47911 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1197.g47911 ⟨trivial, trivial, trivial⟩

theorem a47912 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1197.g47912 ⟨trivial, a47911, trivial⟩

theorem a47913 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1197.g47913 ⟨a47912, a47910, trivial⟩

theorem a47914 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1197.g47914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47915 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1197.g47915 ⟨a47914, trivial, trivial⟩

theorem a47916 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1197.g47916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47917 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1197.g47917 ⟨a47916, trivial, a47915, trivial⟩

theorem a47918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1197.g47918 ⟨trivial, trivial, trivial, trivial⟩

theorem a47919 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1197.g47919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47918, trivial⟩

theorem a47920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1198.g47920 ⟨a47919, trivial, trivial, trivial⟩

theorem a47921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47921 ⟨trivial, a47920, trivial⟩

theorem a47922 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1198.g47922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47923 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47923 ⟨trivial, a47922, trivial⟩

theorem a47924 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1198.g47924 ⟨trivial, a47923, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1198.g47925 ⟨a47924, a47921, trivial, trivial⟩

theorem a47926 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1198.g47926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1198.g47927 ⟨a47926, trivial, trivial, trivial⟩

theorem a47928 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47928 ⟨trivial, a47927, trivial⟩

theorem a47929 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1198.g47929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1198.g47930 ⟨a47929, a47928, trivial, trivial⟩

theorem a47931 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47931 ⟨trivial, a47930, trivial⟩

theorem a47932 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1198.g47932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47933 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1198.g47933 ⟨a47932, a47931, a47925, trivial⟩

theorem a47934 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47934 ⟨trivial, a47933, trivial⟩

theorem a47935 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1198.g47935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47936 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1198.g47936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1198.g47937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47938 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47938 ⟨trivial, a47937, trivial⟩

theorem a47939 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1198.g47939 ⟨trivial, a47938, trivial, a47936, trivial⟩

theorem a47940 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47940 ⟨trivial, a47939, trivial⟩

theorem a47941 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1198.g47941 ⟨trivial, a47940, trivial, trivial, trivial, trivial, trivial, a47935, trivial⟩

theorem a47942 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1198.g47942 ⟨a47941, a47934, trivial, trivial, trivial, a47917, trivial⟩

theorem a47943 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1198.g47943 ⟨a47942, a47913, a47864, trivial⟩

theorem a47944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1198.g47944 ⟨trivial, trivial, trivial⟩

theorem a47945 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47945 ⟨trivial, a47944, trivial⟩

theorem a47946 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1198.g47946 ⟨trivial, a47945, trivial, trivial⟩

theorem a47947 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1198.g47947 ⟨a47946, trivial⟩

theorem a47948 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1198.g47948 ⟨a47947, a47943, trivial⟩

theorem a47949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1198.g47949 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47950 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1198.g47950 ⟨a47949, trivial, trivial⟩

theorem a47951 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47951 ⟨trivial, a47950, trivial⟩

theorem a47952 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1198.g47952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47953 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47953 ⟨trivial, a47952, trivial⟩

theorem a47954 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47954 ⟨trivial, a47953, trivial⟩

theorem a47955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1198.g47955 ⟨trivial, trivial, a47954, trivial, trivial, trivial, trivial, trivial⟩

theorem a47956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1198.g47956 ⟨a47955, trivial, trivial⟩

theorem a47957 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1198.g47957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1198.g47958 ⟨a47957, a47956, trivial⟩

theorem a47959 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1198.g47959 ⟨trivial, a47958, trivial⟩

theorem a47960 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1199.g47960 ⟨trivial, trivial, trivial, trivial⟩

theorem a47961 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1199.g47961 ⟨trivial, trivial, a47960, trivial⟩

theorem a47962 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47962 ⟨trivial, a47961, trivial⟩

theorem a47963 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1199.g47963 ⟨trivial, a47962, trivial, trivial, trivial, trivial, trivial⟩

theorem a47964 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1199.g47964 ⟨a47963, a47959, a47951, trivial⟩

theorem a47965 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1199.g47965 ⟨trivial, trivial, trivial, trivial⟩

theorem a47966 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1199.g47966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1199.g47967 ⟨a47966, trivial, a47965, trivial⟩

theorem a47968 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47968 ⟨trivial, a47967, trivial⟩

theorem a47969 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1199.g47969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47970 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1199.g47970 ⟨a47969, a47968, trivial, trivial⟩

theorem a47971 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1199.g47971 ⟨a47970, trivial⟩

theorem a47972 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1199.g47972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47973 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47973 ⟨trivial, a47972, trivial⟩

theorem a47974 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1199.g47974 ⟨trivial, a47973, trivial, trivial, trivial, trivial, trivial⟩

theorem a47975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1199.g47975 ⟨a47974, trivial, trivial, trivial⟩

theorem a47976 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1199.g47976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47977 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47977 ⟨trivial, a47976, trivial⟩

theorem a47978 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1199.g47978 ⟨trivial, a47977, trivial, trivial, trivial⟩

theorem a47979 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47979 ⟨trivial, a47978, trivial⟩

theorem a47980 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1199.g47980 ⟨trivial, a47979, trivial, trivial, trivial, trivial⟩

theorem a47981 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1199.g47981 ⟨a47980, trivial, a47975, trivial⟩

theorem a47982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1199.g47982 ⟨trivial, trivial, trivial⟩

theorem a47983 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1199.g47983 ⟨trivial, trivial, a47982, trivial⟩

theorem a47984 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1199.g47984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1199.g47985 ⟨a47984, trivial, trivial, trivial, trivial⟩

theorem a47986 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1199.g47986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47987 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1199.g47987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47986, trivial⟩

theorem a47988 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1199.g47988 ⟨a47987, trivial, trivial, trivial, trivial⟩

theorem a47989 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47989 ⟨trivial, a47988, trivial⟩

theorem a47990 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1199.g47990 ⟨trivial, a47989, a47985, trivial⟩

theorem a47991 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1199.g47991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47992 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1199.g47992 ⟨a47991, trivial, trivial, trivial, trivial⟩

theorem a47993 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1199.g47993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47994 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47994 ⟨trivial, a47993, trivial⟩

theorem a47995 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1199.g47995 ⟨trivial, a47994, trivial, trivial⟩

theorem a47996 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1199.g47996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47997 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1199.g47997 ⟨trivial, a47996, trivial⟩

theorem a47998 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1199.g47998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47999 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1199.g47999 ⟨a47998, a47997, a47995, trivial, trivial, trivial, trivial, a47992, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
