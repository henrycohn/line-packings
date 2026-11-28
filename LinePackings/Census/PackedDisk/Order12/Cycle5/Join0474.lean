module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1896
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1897
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1898
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1899
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0473

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75840 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1896.g75840 ⟨a75839, trivial⟩

theorem a75841 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1896.g75841 ⟨a75840, a75838, trivial⟩

theorem a75842 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1896.g75842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75843 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1896.g75843 ⟨a75842, trivial⟩

theorem a75844 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1896.g75844 ⟨trivial, a75843, trivial, trivial⟩

theorem a75845 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1896.g75845 ⟨a75844, a75841, trivial⟩

theorem a75846 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1896.g75846 ⟨trivial, trivial, trivial, trivial⟩

theorem a75847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1896.g75847 ⟨trivial, trivial, trivial, trivial⟩

theorem a75848 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1896.g75848 ⟨trivial, trivial, trivial, trivial⟩

theorem a75849 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75849 ⟨trivial, a75848, trivial⟩

theorem a75850 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75850 ⟨trivial, a75849, trivial⟩

theorem a75851 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1896.g75851 ⟨trivial, a75850, trivial, trivial, trivial, trivial, a75847, trivial⟩

theorem a75852 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1896.g75852 ⟨a75851, a75846, trivial, trivial⟩

theorem a75853 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1896.g75853 ⟨trivial, trivial, trivial, trivial⟩

theorem a75854 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1896.g75854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75855 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1896.g75855 ⟨a75854, trivial, a75853, trivial⟩

theorem a75856 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75856 ⟨trivial, a75855, trivial⟩

theorem a75857 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1896.g75857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75858 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1896.g75858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75859 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75859 ⟨trivial, a75858, trivial⟩

theorem a75860 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1896.g75860 ⟨trivial, a75859, trivial, trivial, trivial, trivial, trivial, a75857, trivial⟩

theorem a75861 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1896.g75861 ⟨a75860, a75856, trivial, trivial, trivial, trivial⟩

theorem a75862 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1896.g75862 ⟨a75861, trivial⟩

theorem a75863 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75863 ⟨trivial, a75862, trivial⟩

theorem a75864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1896.g75864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75865 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75865 ⟨trivial, a75864, trivial⟩

theorem a75866 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75866 ⟨trivial, a75865, trivial⟩

theorem a75867 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75867 ⟨trivial, a75866, trivial⟩

theorem a75868 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1896.g75868 ⟨trivial, a75867, trivial, trivial, trivial⟩

theorem a75869 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1896.g75869 ⟨trivial, trivial, trivial, trivial⟩

theorem a75870 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1896.g75870 ⟨trivial, trivial, a75869, trivial⟩

theorem a75871 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1896.g75871 ⟨trivial, a75870, trivial⟩

theorem a75872 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1896.g75872 ⟨trivial, a75871, trivial, trivial, trivial, trivial⟩

theorem a75873 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1896.g75873 ⟨a75872, trivial⟩

theorem a75874 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1896.g75874 ⟨trivial, a75873, trivial, trivial, trivial, a75868, trivial⟩

theorem a75875 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1896.g75875 ⟨a75874, a75863, trivial, trivial, a75852, trivial⟩

theorem a75876 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1896.g75876 ⟨a75875, a75845, trivial, trivial⟩

theorem a75877 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1896.g75877 ⟨a75876, a75820, trivial⟩

theorem a75878 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1896.g75878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1896.g75879 ⟨a75878, trivial, trivial⟩

theorem a75880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1897.g75880 ⟨trivial, trivial, trivial⟩

theorem a75881 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75881 ⟨trivial, trivial, trivial, trivial⟩

theorem a75882 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75882 ⟨trivial, a75881, trivial⟩

theorem a75883 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75883 ⟨trivial, a75882, trivial⟩

theorem a75884 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1897.g75884 ⟨trivial, a75883, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75885 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1897.g75885 ⟨a75884, trivial, trivial, trivial, trivial, a75880, trivial⟩

theorem a75886 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1897.g75886 ⟨a75885, a75879, trivial, trivial⟩

theorem a75887 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1897.g75887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1897.g75888 ⟨a75887, trivial, trivial, trivial, trivial⟩

theorem a75889 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75889 ⟨trivial, trivial, trivial, trivial⟩

theorem a75890 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1897.g75890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75891 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1897.g75891 ⟨a75890, a75889, trivial, trivial⟩

theorem a75892 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75892 ⟨trivial, a75891, trivial⟩

theorem a75893 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1897.g75893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75894 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75894 ⟨trivial, a75893, trivial⟩

theorem a75895 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1897.g75895 ⟨trivial, a75894, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1897.g75896 ⟨a75895, a75892, trivial, trivial, trivial, a75888, trivial⟩

theorem a75897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1897.g75897 ⟨a75896, a75886, trivial⟩

theorem a75898 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1897.g75898 ⟨trivial, trivial, trivial⟩

theorem a75899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1897.g75899 ⟨trivial, trivial, trivial⟩

theorem a75900 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1897.g75900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75901 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1897.g75901 ⟨a75900, a75899, trivial, trivial⟩

theorem a75902 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75902 ⟨trivial, trivial, trivial, trivial⟩

theorem a75903 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75903 ⟨trivial, a75902, trivial⟩

theorem a75904 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1897.g75904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75905 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75905 ⟨trivial, a75904, trivial⟩

theorem a75906 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1897.g75906 ⟨trivial, a75905, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75907 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1897.g75907 ⟨a75906, a75903, a75901, trivial⟩

theorem a75908 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75908 ⟨trivial, trivial, trivial, trivial⟩

theorem a75909 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75909 ⟨trivial, a75908, trivial⟩

theorem a75910 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1897.g75910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1897.g75911 ⟨a75910, a75909, trivial, trivial, trivial, trivial⟩

theorem a75912 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75912 ⟨trivial, trivial, trivial, trivial⟩

theorem a75913 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1897.g75913 ⟨trivial, trivial, trivial, trivial⟩

theorem a75914 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75914 ⟨trivial, a75913, trivial⟩

theorem a75915 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1897.g75915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75916 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block1897.g75916 ⟨a75915, a75914, a75912, trivial, trivial, trivial⟩

theorem a75917 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1897.g75917 ⟨trivial, a75916, trivial⟩

theorem a75918 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1897.g75918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75919 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1897.g75919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75920 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75920 ⟨trivial, a75919, trivial⟩

theorem a75921 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1898.g75921 ⟨trivial, a75920, trivial, trivial, trivial, trivial, a75918, trivial⟩

theorem a75922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1898.g75922 ⟨a75921, a75917, trivial, a75911, trivial⟩

theorem a75923 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1898.g75923 ⟨a75922, trivial⟩

theorem a75924 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75924 ⟨trivial, a75923, trivial⟩

theorem a75925 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75925 ⟨trivial, a75924, trivial⟩

theorem a75926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1898.g75926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75927 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75927 ⟨trivial, a75926, trivial⟩

theorem a75928 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1898.g75928 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75929 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1898.g75929 ⟨a75928, a75927, trivial⟩

theorem a75930 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75930 ⟨trivial, a75929, trivial⟩

theorem a75931 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1898.g75931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75932 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1898.g75932 ⟨a75931, a75930, trivial, trivial, trivial⟩

theorem a75933 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1898.g75933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75934 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1898.g75934 ⟨a75933, a75932, trivial⟩

theorem a75935 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75935 ⟨trivial, a75934, trivial⟩

theorem a75936 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1898.g75936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1898.g75937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75938 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75938 ⟨trivial, a75937, trivial⟩

theorem a75939 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1898.g75939 ⟨trivial, a75938, trivial, a75936, trivial⟩

theorem a75940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1898.g75940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75941 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1898.g75941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75942 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75942 ⟨trivial, a75941, trivial⟩

theorem a75943 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1898.g75943 ⟨trivial, a75942, trivial, a75940, trivial⟩

theorem a75944 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1898.g75944 ⟨a75943, trivial⟩

theorem a75945 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75945 ⟨trivial, a75944, trivial⟩

theorem a75946 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1898.g75946 ⟨trivial, trivial, trivial⟩

theorem a75947 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75947 ⟨trivial, a75946, trivial⟩

theorem a75948 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1898.g75948 ⟨trivial, a75947, trivial, trivial, trivial, trivial⟩

theorem a75949 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1898.g75949 ⟨trivial, trivial, trivial⟩

theorem a75950 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75950 ⟨trivial, a75949, trivial⟩

theorem a75951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1898.g75951 ⟨trivial, a75950, trivial, trivial, trivial, trivial⟩

theorem a75952 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75952 ⟨trivial, a75951, trivial⟩

theorem a75953 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1898.g75953 ⟨trivial, a75952, a75948, trivial⟩

theorem a75954 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1898.g75954 ⟨trivial, a75953, trivial⟩

theorem a75955 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1898.g75955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75956 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1898.g75956 ⟨a75955, a75954, a75945, trivial, trivial, trivial, a75939, trivial⟩

theorem a75957 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1898.g75957 ⟨a75956, a75935, a75925, trivial, trivial, a75907, trivial⟩

theorem a75958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1898.g75958 ⟨a75957, a75898, trivial, a75897, trivial⟩

theorem a75959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1898.g75959 ⟨a75958, a75877, trivial⟩

theorem a75960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1899.g75960 ⟨trivial, trivial, trivial⟩

theorem a75961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75961 ⟨trivial, a75960, trivial⟩

theorem a75962 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1899.g75962 ⟨trivial, trivial, trivial⟩

theorem a75963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1899.g75963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75964 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75964 ⟨trivial, a75963, trivial⟩

theorem a75965 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75965 ⟨trivial, a75964, trivial⟩

theorem a75966 : GoodAt (mkPar 12 5) tab12 [5, 3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75966 ⟨trivial, a75965, trivial⟩

theorem a75967 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1899.g75967 ⟨trivial, a75966, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75968 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1899.g75968 ⟨a75967, a75962, trivial, trivial, trivial⟩

theorem a75969 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1899.g75969 ⟨a75968, a75961, trivial, trivial⟩

theorem a75970 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1899.g75970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1899.g75971 ⟨a75970, trivial, trivial, trivial⟩

theorem a75972 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1899.g75972 ⟨trivial, trivial, trivial⟩

theorem a75973 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75973 ⟨trivial, a75972, trivial⟩

theorem a75974 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1899.g75974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75975 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1899.g75975 ⟨a75974, trivial, trivial, trivial⟩

theorem a75976 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75976 ⟨trivial, a75975, trivial⟩

theorem a75977 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1899.g75977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75978 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75978 ⟨trivial, a75977, trivial⟩

theorem a75979 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1899.g75979 ⟨trivial, a75978, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1899.g75980 ⟨a75979, a75976, a75973, trivial, trivial, a75971, trivial⟩

theorem a75981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1899.g75981 ⟨a75980, a75969, trivial⟩

theorem a75982 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1899.g75982 ⟨trivial, trivial, trivial⟩

theorem a75983 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1899.g75983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75984 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1899.g75984 ⟨a75983, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1899.g75985 ⟨a75984, a75982, trivial, trivial⟩

theorem a75986 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1899.g75986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1899.g75987 ⟨a75986, trivial, trivial, trivial, trivial⟩

theorem a75988 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1899.g75988 ⟨trivial, trivial, trivial, trivial⟩

theorem a75989 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75989 ⟨trivial, a75988, trivial⟩

theorem a75990 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1899.g75990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75991 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1899.g75991 ⟨a75990, a75989, trivial, trivial, trivial, a75987, trivial⟩

theorem a75992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1899.g75992 ⟨a75991, a75985, trivial⟩

theorem a75993 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75993 ⟨trivial, a75992, trivial⟩

theorem a75994 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1899.g75994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75995 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1899.g75995 ⟨a75994, trivial, trivial, trivial⟩

theorem a75996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1899.g75996 ⟨trivial, trivial, trivial, trivial⟩

theorem a75997 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1899.g75997 ⟨trivial, a75996, trivial⟩

theorem a75998 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1899.g75998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1899.g75999 ⟨a75998, a75997, a75995, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
