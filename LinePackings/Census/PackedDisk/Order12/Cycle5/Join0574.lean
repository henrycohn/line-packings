module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2296
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2297
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2298
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2299
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0573

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91840 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91840 ⟨trivial, trivial, trivial⟩

theorem a91841 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2296.g91841 ⟨trivial, trivial, a91840, trivial, trivial, trivial, trivial, a91839, trivial⟩

theorem a91842 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2296.g91842 ⟨a91841, a91838, a91835, trivial, trivial, trivial, a91829, trivial⟩

theorem a91843 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2296.g91843 ⟨a91842, a91821, trivial, trivial⟩

theorem a91844 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91844 ⟨trivial, trivial, trivial⟩

theorem a91845 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2296.g91845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91846 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2296.g91846 ⟨a91845, a91844, trivial, trivial⟩

theorem a91847 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91847 ⟨trivial, a91846, trivial⟩

theorem a91848 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2296.g91848 ⟨a91847, a91843, trivial⟩

theorem a91849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2296.g91849 ⟨a91848, a91807, trivial⟩

theorem a91850 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91850 ⟨trivial, trivial, trivial⟩

theorem a91851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91851 ⟨trivial, a91850, trivial⟩

theorem a91852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91852 ⟨trivial, a91851, trivial⟩

theorem a91853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2296.g91853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91854 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91854 ⟨trivial, a91853, trivial⟩

theorem a91855 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2296.g91855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2296.g91856 ⟨a91855, trivial, a91854, trivial⟩

theorem a91857 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91857 ⟨trivial, trivial, trivial⟩

theorem a91858 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91858 ⟨trivial, a91857, trivial⟩

theorem a91859 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2296.g91859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91860 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2296.g91860 ⟨trivial, trivial, trivial, trivial, trivial, a91859, trivial⟩

theorem a91861 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2296.g91861 ⟨a91860, a91858, trivial, trivial, trivial, a91856, trivial⟩

theorem a91862 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2296.g91862 ⟨a91861, a91852, trivial, trivial⟩

theorem a91863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91863 ⟨trivial, trivial, trivial⟩

theorem a91864 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91864 ⟨trivial, a91863, trivial⟩

theorem a91865 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91865 ⟨trivial, trivial, trivial⟩

theorem a91866 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2296.g91866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91867 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2296.g91867 ⟨a91866, trivial, a91865, trivial⟩

theorem a91868 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91868 ⟨trivial, trivial, trivial⟩

theorem a91869 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91869 ⟨trivial, a91868, trivial⟩

theorem a91870 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2296.g91870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91871 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2296.g91871 ⟨trivial, trivial, trivial, trivial, trivial, a91870, trivial⟩

theorem a91872 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2296.g91872 ⟨a91871, a91869, trivial, trivial, trivial, a91867, trivial⟩

theorem a91873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2296.g91873 ⟨a91872, a91864, trivial, trivial⟩

theorem a91874 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91874 ⟨trivial, a91873, trivial⟩

theorem a91875 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2296.g91875 ⟨trivial, trivial, trivial, trivial⟩

theorem a91876 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2296.g91876 ⟨trivial, trivial, trivial, a91875, trivial⟩

theorem a91877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2296.g91877 ⟨a91876, a91874, trivial, a91862, trivial⟩

theorem a91878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2296.g91878 ⟨trivial, trivial, trivial⟩

theorem a91879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2296.g91879 ⟨trivial, a91878, trivial⟩

theorem a91880 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91880 ⟨trivial, a91879, trivial⟩

theorem a91881 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2297.g91881 ⟨trivial, trivial, trivial⟩

theorem a91882 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2297.g91882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2297.g91883 ⟨a91882, trivial, a91881, trivial⟩

theorem a91884 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2297.g91884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91885 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2297.g91885 ⟨trivial, trivial, trivial, trivial, trivial, a91884, trivial⟩

theorem a91886 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2297.g91886 ⟨a91885, trivial, trivial, trivial, trivial, a91883, trivial⟩

theorem a91887 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2297.g91887 ⟨a91886, a91880, trivial, trivial⟩

theorem a91888 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91888 ⟨trivial, a91887, trivial⟩

theorem a91889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2297.g91889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91890 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91890 ⟨trivial, a91889, trivial⟩

theorem a91891 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91891 ⟨trivial, a91890, trivial⟩

theorem a91892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91892 ⟨trivial, a91891, trivial⟩

theorem a91893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91893 ⟨trivial, a91892, trivial⟩

theorem a91894 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91894 ⟨trivial, a91893, trivial⟩

theorem a91895 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2297.g91895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91896 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2297.g91896 ⟨a91895, a91894, trivial, trivial⟩

theorem a91897 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2297.g91897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91898 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2297.g91898 ⟨trivial, trivial, trivial, trivial⟩

theorem a91899 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91899 ⟨trivial, a91898, trivial⟩

theorem a91900 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2297.g91900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91901 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block2297.g91901 ⟨a91900, a91899, trivial, a91897, a91896, trivial⟩

theorem a91902 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2297.g91902 ⟨a91901, a91888, a91877, trivial⟩

theorem a91903 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2297.g91903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91904 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2297.g91904 ⟨a91903, trivial, trivial, trivial, trivial, trivial⟩

theorem a91905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91905 ⟨trivial, a91904, trivial⟩

theorem a91906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91906 ⟨trivial, a91905, trivial⟩

theorem a91907 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91907 ⟨trivial, a91906, trivial⟩

theorem a91908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2297.g91908 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91909 ⟨trivial, a91908, trivial⟩

theorem a91910 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91910 ⟨trivial, a91909, trivial⟩

theorem a91911 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91911 ⟨trivial, a91910, trivial⟩

theorem a91912 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91912 ⟨trivial, a91911, trivial⟩

theorem a91913 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2297.g91913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91914 ⟨trivial, a91913, trivial⟩

theorem a91915 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91915 ⟨trivial, a91914, trivial⟩

theorem a91916 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2297.g91916 ⟨trivial, a91915, trivial⟩

theorem a91917 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2297.g91917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91916, trivial⟩

theorem a91918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2297.g91918 ⟨a91917, a91912, trivial, trivial, a91907, trivial⟩

theorem a91919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2297.g91919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91920 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91920 ⟨trivial, a91919, trivial⟩

theorem a91921 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91921 ⟨trivial, a91920, trivial⟩

theorem a91922 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91922 ⟨trivial, a91921, trivial⟩

theorem a91923 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2298.g91923 ⟨trivial, trivial, trivial, trivial, trivial, a91922, trivial⟩

theorem a91924 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2298.g91924 ⟨a91923, a91918, trivial⟩

theorem a91925 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2298.g91925 ⟨trivial, trivial, trivial, trivial⟩

theorem a91926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2298.g91926 ⟨trivial, a91925, trivial, trivial, trivial, trivial, trivial⟩

theorem a91927 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2298.g91927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91928 ⟨trivial, a91927, trivial⟩

theorem a91929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2298.g91929 ⟨trivial, a91928, trivial, a91926, trivial⟩

theorem a91930 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91930 ⟨trivial, a91929, trivial⟩

theorem a91931 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2298.g91931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91932 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2298.g91932 ⟨a91931, trivial, a91930, trivial⟩

theorem a91933 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2298.g91933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91934 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91934 ⟨trivial, a91933, trivial⟩

theorem a91935 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2298.g91935 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2298.g91936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91937 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2298.g91937 ⟨trivial, trivial, trivial, a91936, trivial⟩

theorem a91938 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91938 ⟨trivial, a91937, trivial⟩

theorem a91939 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2298.g91939 ⟨trivial, trivial, a91938, trivial⟩

theorem a91940 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91940 ⟨trivial, a91939, trivial⟩

theorem a91941 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2298.g91941 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91942 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91942 ⟨trivial, a91941, trivial⟩

theorem a91943 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2298.g91943 ⟨trivial, trivial, a91942, trivial⟩

theorem a91944 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2298.g91944 ⟨trivial, trivial, trivial, trivial⟩

theorem a91945 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2298.g91945 ⟨a91944, trivial⟩

theorem a91946 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2298.g91946 ⟨a91945, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a91943, trivial⟩

theorem a91947 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2298.g91947 ⟨a91946, a91940, trivial, a91935, a91934, trivial, trivial, a91932, trivial⟩

theorem a91948 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2298.g91948 ⟨a91947, trivial, a91924, trivial, trivial⟩

theorem a91949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2298.g91949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91950 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91950 ⟨trivial, a91949, trivial⟩

theorem a91951 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2298.g91951 ⟨trivial, a91950, trivial, trivial⟩

theorem a91952 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91952 ⟨trivial, a91951, trivial⟩

theorem a91953 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2298.g91953 ⟨trivial, trivial, trivial⟩

theorem a91954 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91954 ⟨trivial, a91953, trivial⟩

theorem a91955 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2298.g91955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91956 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2298.g91956 ⟨a91955, a91954, trivial, trivial, trivial⟩

theorem a91957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2298.g91957 ⟨trivial, trivial, trivial⟩

theorem a91958 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2298.g91958 ⟨trivial, a91957, trivial⟩

theorem a91959 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2298.g91959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2299.g91960 ⟨a91959, a91958, trivial, trivial, trivial⟩

theorem a91961 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91961 ⟨trivial, a91960, trivial⟩

theorem a91962 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2299.g91962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91963 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2299.g91963 ⟨a91962, a91961, trivial, a91956, trivial⟩

theorem a91964 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2299.g91964 ⟨trivial, trivial, trivial⟩

theorem a91965 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91965 ⟨trivial, a91964, trivial⟩

theorem a91966 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2299.g91966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91967 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2299.g91967 ⟨a91966, a91965, trivial, trivial, trivial⟩

theorem a91968 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91968 ⟨trivial, a91967, trivial⟩

theorem a91969 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2299.g91969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91970 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2299.g91970 ⟨trivial, trivial, trivial, trivial, a91969, trivial⟩

theorem a91971 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2299.g91971 ⟨a91970, a91968, a91963, trivial⟩

theorem a91972 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2299.g91972 ⟨trivial, trivial, trivial, trivial⟩

theorem a91973 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2299.g91973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91974 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2299.g91974 ⟨a91973, a91972, trivial, trivial⟩

theorem a91975 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2299.g91975 ⟨trivial, trivial, trivial, trivial⟩

theorem a91976 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2299.g91976 ⟨trivial, trivial, trivial, trivial⟩

theorem a91977 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2299.g91977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91976, trivial⟩

theorem a91978 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2299.g91978 ⟨a91977, a91975, trivial, trivial⟩

theorem a91979 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91979 ⟨trivial, a91978, trivial⟩

theorem a91980 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2299.g91980 ⟨trivial, a91979, trivial, a91974, trivial⟩

theorem a91981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2299.g91981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91982 ⟨trivial, a91981, trivial⟩

theorem a91983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91983 ⟨trivial, a91982, trivial⟩

theorem a91984 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91984 ⟨trivial, a91983, trivial⟩

theorem a91985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2299.g91985 ⟨trivial, trivial, trivial, trivial, a91984, trivial⟩

theorem a91986 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2299.g91986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91987 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91987 ⟨trivial, a91986, trivial⟩

theorem a91988 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91988 ⟨trivial, a91987, trivial⟩

theorem a91989 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91989 ⟨trivial, a91988, trivial⟩

theorem a91990 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91990 ⟨trivial, a91989, trivial⟩

theorem a91991 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2299.g91991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91992 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2299.g91992 ⟨a91991, a91990, a91985, trivial⟩

theorem a91993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2299.g91993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91994 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2299.g91994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91995 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91995 ⟨trivial, a91994, trivial⟩

theorem a91996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2299.g91996 ⟨trivial, a91995, trivial, trivial, a91993, trivial⟩

theorem a91997 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2299.g91997 ⟨trivial, a91996, trivial⟩

theorem a91998 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2299.g91998 ⟨trivial, trivial, a91997, trivial⟩

theorem a91999 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2299.g91999 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
