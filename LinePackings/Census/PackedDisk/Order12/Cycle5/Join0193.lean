module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0772
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0773
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0774
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0775
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0189
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0192

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a30880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30880 ⟨trivial, a30879, trivial⟩

theorem a30881 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0772.g30881 ⟨trivial, trivial, a30880, trivial⟩

theorem a30882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30883 ⟨trivial, a30882, trivial⟩

theorem a30884 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30885 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0772.g30885 ⟨trivial, trivial, trivial, a30884, trivial⟩

theorem a30886 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0772.g30886 ⟨trivial, trivial, trivial⟩

theorem a30887 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30887 ⟨trivial, a30886, trivial⟩

theorem a30888 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0772.g30888 ⟨trivial, a30887, trivial, trivial⟩

theorem a30889 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0772.g30889 ⟨trivial, trivial, a30888, trivial, trivial⟩

theorem a30890 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30891 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30891 ⟨trivial, a30890, trivial⟩

theorem a30892 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30892 ⟨trivial, a30891, trivial⟩

theorem a30893 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0772.g30893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30894 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0772.g30894 ⟨a30893, a30892, a30889, a30885, trivial, trivial, a30883, trivial⟩

theorem a30895 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0772.g30895 ⟨a30894, trivial, trivial⟩

theorem a30896 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0772.g30896 ⟨trivial, trivial, trivial, trivial⟩

theorem a30897 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0772.g30897 ⟨trivial, trivial, a30896, trivial, trivial, trivial, trivial, trivial⟩

theorem a30898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0772.g30898 ⟨a30897, trivial, trivial⟩

theorem a30899 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30899 ⟨trivial, a30898, trivial⟩

theorem a30900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0772.g30900 ⟨trivial, trivial, trivial⟩

theorem a30901 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30901 ⟨trivial, a30900, trivial⟩

theorem a30902 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0772.g30902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30903 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0772.g30903 ⟨a30902, a30901, trivial, trivial⟩

theorem a30904 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0772.g30904 ⟨trivial, trivial, trivial, trivial⟩

theorem a30905 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0772.g30905 ⟨trivial, trivial, a30904, trivial, trivial⟩

theorem a30906 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0772.g30906 ⟨trivial, trivial, trivial, trivial⟩

theorem a30907 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30907 ⟨trivial, a30906, trivial⟩

theorem a30908 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 86 Block0772.g30908 ⟨trivial, a30907, trivial, a30905, trivial, trivial, a30903, trivial⟩

theorem a30909 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0772.g30909 ⟨a30908, a30899, a30895, trivial⟩

theorem a30910 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30910 ⟨trivial, a30909, trivial⟩

theorem a30911 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30912 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30912 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30913 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0772.g30913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30914 ⟨trivial, a30913, trivial⟩

theorem a30915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30915 ⟨trivial, a30914, trivial⟩

theorem a30916 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0772.g30916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30917 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0772.g30917 ⟨a30916, a30915, trivial, trivial⟩

theorem a30918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0772.g30918 ⟨trivial, trivial, trivial⟩

theorem a30919 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0772.g30919 ⟨trivial, a30918, trivial⟩

theorem a30920 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0773.g30920 ⟨trivial, a30919, trivial, trivial⟩

theorem a30921 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30921 ⟨trivial, a30920, trivial⟩

theorem a30922 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0773.g30922 ⟨trivial, a30921, trivial, a30917, trivial⟩

theorem a30923 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30923 ⟨trivial, a30922, trivial⟩

theorem a30924 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0773.g30924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30925 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0773.g30925 ⟨a30924, a30923, trivial, a30912, trivial, trivial, trivial, a30911, trivial⟩

theorem a30926 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0773.g30926 ⟨a30925, a30910, a30881, a30877, a30872, trivial⟩

theorem a30927 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0773.g30927 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30928 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30928 ⟨trivial, a30927, trivial⟩

theorem a30929 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0773.g30929 ⟨a30928, a30926, trivial⟩

theorem a30930 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0773.g30930 ⟨trivial, trivial, trivial, trivial⟩

theorem a30931 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0773.g30931 ⟨trivial, trivial, trivial⟩

theorem a30932 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0773.g30932 ⟨trivial, trivial, a30931, trivial⟩

theorem a30933 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30933 ⟨trivial, a30932, trivial⟩

theorem a30934 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0773.g30934 ⟨trivial, a30933, trivial, trivial, trivial, a30930, trivial⟩

theorem a30935 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0773.g30935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30936 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0773.g30936 ⟨trivial, trivial, a30935, trivial⟩

theorem a30937 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0773.g30937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30938 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30938 ⟨trivial, a30937, trivial⟩

theorem a30939 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0773.g30939 ⟨trivial, a30938, a30936, trivial, trivial⟩

theorem a30940 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0773.g30940 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30941 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0773.g30941 ⟨trivial, trivial, a30940, trivial⟩

theorem a30942 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0773.g30942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0773.g30943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30944 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0773.g30944 ⟨a30943, trivial, trivial⟩

theorem a30945 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0773.g30945 ⟨trivial, trivial, trivial, a30944, trivial⟩

theorem a30946 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30946 ⟨trivial, a30945, trivial⟩

theorem a30947 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0773.g30947 ⟨trivial, a30946, trivial, trivial, trivial, a30942, trivial⟩

theorem a30948 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30948 ⟨trivial, a30947, trivial⟩

theorem a30949 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0773.g30949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30950 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 62 Block0773.g30950 ⟨a30949, a30948, a30941, a30939, trivial, trivial, trivial, trivial, trivial, a30934, trivial⟩

theorem a30951 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0773.g30951 ⟨a30950, a30929, a30849, a30838, a30832, trivial, trivial, a30831, trivial⟩

theorem a30952 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0773.g30952 ⟨a30951, a30765, a30339, a30303, a30292, trivial⟩

theorem a30953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0773.g30953 ⟨trivial, trivial, trivial, trivial⟩

theorem a30954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30954 ⟨trivial, a30953, trivial⟩

theorem a30955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30955 ⟨trivial, a30954, trivial⟩

theorem a30956 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0773.g30956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30957 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0773.g30957 ⟨a30956, a30955, trivial, trivial⟩

theorem a30958 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0773.g30958 ⟨trivial, a30957, trivial⟩

theorem a30959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0773.g30959 ⟨a30958, trivial⟩

theorem a30960 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0774.g30960 ⟨trivial, trivial, trivial, trivial⟩

theorem a30961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30961 ⟨trivial, a30960, trivial⟩

theorem a30962 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30962 ⟨trivial, a30961, trivial⟩

theorem a30963 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0774.g30963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30964 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0774.g30964 ⟨a30963, a30962, trivial, trivial⟩

theorem a30965 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0774.g30965 ⟨trivial, trivial, trivial, trivial⟩

theorem a30966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30966 ⟨trivial, a30965, trivial⟩

theorem a30967 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30967 ⟨trivial, a30966, trivial⟩

theorem a30968 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0774.g30968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30969 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0774.g30969 ⟨a30968, a30967, trivial, trivial⟩

theorem a30970 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30970 ⟨trivial, a30969, trivial⟩

theorem a30971 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0774.g30971 ⟨trivial, a30970, a30964, trivial⟩

theorem a30972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0774.g30972 ⟨a30971, a30959, trivial⟩

theorem a30973 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0774.g30973 ⟨trivial, trivial, trivial, trivial⟩

theorem a30974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30974 ⟨trivial, a30973, trivial⟩

theorem a30975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30975 ⟨trivial, a30974, trivial⟩

theorem a30976 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0774.g30976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30977 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0774.g30977 ⟨a30976, a30975, trivial, trivial⟩

theorem a30978 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0774.g30978 ⟨trivial, trivial, a30977, trivial⟩

theorem a30979 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0774.g30979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0774.g30980 ⟨a30979, trivial, trivial⟩

theorem a30981 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30981 ⟨trivial, a30980, trivial⟩

theorem a30982 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0774.g30982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30983 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0774.g30983 ⟨a30982, a30981, trivial, trivial⟩

theorem a30984 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30984 ⟨trivial, a30983, trivial⟩

theorem a30985 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0774.g30985 ⟨trivial, a30984, a30978, trivial, trivial⟩

theorem a30986 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0774.g30986 ⟨trivial, trivial, trivial⟩

theorem a30987 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0774.g30987 ⟨trivial, a30986, trivial⟩

theorem a30988 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0774.g30988 ⟨trivial, a30987, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30989 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0774.g30989 ⟨a30988, trivial, trivial⟩

theorem a30990 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0774.g30990 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30991 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0774.g30991 ⟨a30990, trivial⟩

theorem a30992 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0774.g30992 ⟨a30991, trivial⟩

theorem a30993 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0774.g30993 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30994 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0774.g30994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30995 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0774.g30995 ⟨a30994, trivial⟩

theorem a30996 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0774.g30996 ⟨trivial, a30995, a30993, trivial⟩

theorem a30997 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0774.g30997 ⟨a30996, a30992, a30989, trivial⟩

theorem a30998 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0774.g30998 ⟨trivial, trivial, trivial, trivial⟩

theorem a30999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0774.g30999 ⟨trivial, trivial, trivial, trivial⟩

theorem a31000 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31000 ⟨trivial, a30999, trivial⟩

theorem a31001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0775.g31001 ⟨trivial, a31000, trivial, a30998, trivial⟩

theorem a31002 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0775.g31002 ⟨trivial, trivial, trivial, trivial⟩

theorem a31003 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31003 ⟨trivial, a31002, trivial⟩

theorem a31004 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0775.g31004 ⟨trivial, a31003, a31001, trivial⟩

theorem a31005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31006 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0775.g31006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31007 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0775.g31007 ⟨a31006, trivial, trivial, a31005, trivial⟩

theorem a31008 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31009 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0775.g31009 ⟨trivial, trivial, trivial, a31008, trivial⟩

theorem a31010 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31011 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0775.g31011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31012 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0775.g31012 ⟨trivial, trivial, a31011, trivial⟩

theorem a31013 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31013 ⟨trivial, a31012, trivial⟩

theorem a31014 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0775.g31014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31015 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0775.g31015 ⟨a31014, a31013, a31010, a31009, trivial, trivial, trivial, a31007, trivial⟩

theorem a31016 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0775.g31016 ⟨a31015, a31004, trivial, trivial⟩

theorem a31017 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31017 ⟨trivial, a31016, trivial⟩

theorem a31018 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0775.g31018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31019 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0775.g31019 ⟨a31018, trivial, trivial, trivial⟩

theorem a31020 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31021 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0775.g31021 ⟨a31020, trivial⟩

theorem a31022 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31023 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0775.g31023 ⟨a31022, trivial⟩

theorem a31024 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0775.g31024 ⟨trivial, a31023, a31021, trivial, trivial⟩

theorem a31025 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0775.g31025 ⟨trivial, trivial, trivial, trivial⟩

theorem a31026 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0775.g31026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0775.g31027 ⟨trivial, trivial, a31026, trivial⟩

theorem a31028 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31028 ⟨trivial, a31027, trivial⟩

theorem a31029 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0775.g31029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31030 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0775.g31030 ⟨a31029, a31028, trivial, trivial, trivial⟩

theorem a31031 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0775.g31031 ⟨trivial, a31030, trivial⟩

theorem a31032 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 70 Block0775.g31032 ⟨trivial, a31031, a31025, a31024, trivial, trivial, a31019, trivial⟩

theorem a31033 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0775.g31033 ⟨a31032, a31017, a30997, a30985, trivial, trivial⟩

theorem a31034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0775.g31034 ⟨a31033, a30972, trivial, trivial⟩

theorem a31035 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0775.g31035 ⟨trivial, trivial, trivial⟩

theorem a31036 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0775.g31036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31037 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0775.g31037 ⟨a31036, trivial, trivial, trivial, a31035, trivial⟩

theorem a31038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0775.g31038 ⟨a31037, trivial, trivial, trivial, trivial⟩

theorem a31039 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0775.g31039 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
