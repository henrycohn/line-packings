module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0772
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0773
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0774
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0775
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0182
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0189
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0190
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0192

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30880 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30880 ⟨trivial, a30879, trivial⟩

theorem a30881 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0772.g30881 ⟨trivial, a30880, trivial, a30877, trivial⟩

theorem a30882 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30882 ⟨trivial, a30881, trivial⟩

theorem a30883 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0772.g30883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30884 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0772.g30884 ⟨a30883, a30882, trivial, trivial, trivial, trivial, trivial, a30876, trivial⟩

theorem a30885 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0772.g30885 ⟨a30884, a30871, a30832, a30827, a30826, trivial⟩

theorem a30886 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30886 ⟨trivial, trivial, trivial, trivial⟩

theorem a30887 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30887 ⟨trivial, a30886, trivial⟩

theorem a30888 : GoodAt (mkPar 11 4) tab11 [0, 1, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0772.g30888 ⟨trivial, a30887, trivial, trivial, trivial, trivial⟩

theorem a30889 : GoodAt (mkPar 11 4) tab11 [1, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30889 ⟨trivial, a30888, trivial⟩

theorem a30890 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0772.g30890 ⟨a30889, a30885, trivial⟩

theorem a30891 : GoodAt (mkPar 11 4) tab11 [0, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30891 ⟨trivial, trivial, trivial, trivial⟩

theorem a30892 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0772.g30892 ⟨trivial, trivial, trivial⟩

theorem a30893 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30893 ⟨trivial, a30892, trivial⟩

theorem a30894 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30894 ⟨trivial, trivial, trivial, trivial⟩

theorem a30895 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0772.g30895 ⟨trivial, a30894, a30893, trivial⟩

theorem a30896 : GoodAt (mkPar 11 4) tab11 [3, 0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30896 ⟨trivial, a30895, trivial⟩

theorem a30897 : GoodAt (mkPar 11 4) tab11 [0, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0772.g30897 ⟨trivial, a30896, trivial, trivial, a30891, trivial⟩

theorem a30898 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0772.g30898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30899 : GoodAt (mkPar 11 4) tab11 [1, 5, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0772.g30899 ⟨trivial, trivial, a30898, trivial⟩

theorem a30900 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0772.g30900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30901 : GoodAt (mkPar 11 4) tab11 [2, 5, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30901 ⟨trivial, a30900, trivial⟩

theorem a30902 : GoodAt (mkPar 11 4) tab11 [5, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0772.g30902 ⟨trivial, a30901, a30899, trivial, trivial⟩

theorem a30903 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30903 ⟨trivial, trivial, trivial, trivial⟩

theorem a30904 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30904 ⟨trivial, a30903, trivial⟩

theorem a30905 : GoodAt (mkPar 11 4) tab11 [0, 6, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0772.g30905 ⟨trivial, a30904, trivial, trivial, trivial, trivial⟩

theorem a30906 : GoodAt (mkPar 11 4) tab11 [6, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0772.g30906 ⟨trivial, trivial, a30905, trivial⟩

theorem a30907 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0772.g30907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30908 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0772.g30908 ⟨a30907, trivial, trivial, trivial, trivial⟩

theorem a30909 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0772.g30909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30910 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30910 ⟨trivial, trivial, trivial, trivial⟩

theorem a30911 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0772.g30911 ⟨trivial, trivial, a30910, trivial⟩

theorem a30912 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0772.g30912 ⟨trivial, trivial, trivial, trivial⟩

theorem a30913 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0772.g30913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30914 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0772.g30914 ⟨a30913, trivial, a30912, trivial⟩

theorem a30915 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0772.g30915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30916 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0772.g30916 ⟨trivial, trivial, a30915, trivial⟩

theorem a30917 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0772.g30917 ⟨trivial, a30916, trivial⟩

theorem a30918 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0772.g30918 ⟨trivial, a30917, trivial, trivial⟩

theorem a30919 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0772.g30919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30920 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0773.g30920 ⟨a30919, a30918, trivial, a30914, trivial⟩

theorem a30921 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30921 ⟨trivial, a30920, trivial⟩

theorem a30922 : GoodAt (mkPar 11 4) tab11 [5, 0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0773.g30922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30923 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0773.g30923 ⟨a30922, a30921, a30911, a30909, trivial, a30908, trivial⟩

theorem a30924 : GoodAt (mkPar 11 4) tab11 [7, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30924 ⟨trivial, a30923, trivial⟩

theorem a30925 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 7, 8, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0773.g30925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30926 : GoodAt (mkPar 11 4) tab11 [5, 0, 7, 8, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30926 ⟨a30925, trivial⟩

theorem a30927 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0773.g30927 ⟨a30926, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30928 : GoodAt (mkPar 11 4) tab11 [7, 8, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30928 ⟨a30927, trivial⟩

theorem a30929 : GoodAt (mkPar 11 4) tab11 [8, 8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 127 Block0773.g30929 ⟨a30928, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30930 : GoodAt (mkPar 11 4) tab11 [8, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 30 Block0773.g30930 ⟨a30929, a30924, a30906, a30902, trivial, trivial, trivial, trivial, a30897, trivial⟩

theorem a30931 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 6 Block0773.g30931 ⟨a30930, a30890, a30810, a30792, a30782, a30780, trivial, trivial, a30779, trivial⟩

theorem a30932 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0773.g30932 ⟨a30931, a30741, a30471, a30430, trivial, a30412, trivial⟩

theorem a30933 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0773.g30933 ⟨a30932, a30247, a29234, a29128, trivial⟩

theorem a30934 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0773.g30934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30935 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30935 ⟨a30934, trivial⟩

theorem a30936 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30936 ⟨a30935, trivial⟩

theorem a30937 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30937 ⟨a30936, trivial⟩

theorem a30938 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0773.g30938 ⟨trivial, trivial, trivial⟩

theorem a30939 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30939 ⟨trivial, a30938, trivial⟩

theorem a30940 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0773.g30940 ⟨trivial, trivial, trivial, trivial⟩

theorem a30941 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0773.g30941 ⟨trivial, trivial, trivial⟩

theorem a30942 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0773.g30942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30943 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0773.g30943 ⟨a30942, a30941, trivial, trivial, a30940, trivial⟩

theorem a30944 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0773.g30944 ⟨a30943, a30939, trivial, trivial⟩

theorem a30945 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30945 ⟨trivial, a30944, trivial⟩

theorem a30946 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0773.g30946 ⟨a30945, trivial⟩

theorem a30947 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0773.g30947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30948 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0773.g30948 ⟨a30947, trivial, trivial⟩

theorem a30949 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0773.g30949 ⟨trivial, trivial, trivial, trivial⟩

theorem a30950 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0773.g30950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30951 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0773.g30951 ⟨a30950, trivial, trivial, trivial, a30949, trivial⟩

theorem a30952 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0773.g30952 ⟨a30951, trivial, trivial, trivial⟩

theorem a30953 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30953 ⟨trivial, a30952, trivial⟩

theorem a30954 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0773.g30954 ⟨trivial, trivial, trivial, trivial⟩

theorem a30955 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0773.g30955 ⟨a30954, a30953, a30948, trivial⟩

theorem a30956 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0773.g30956 ⟨a30955, a30946, trivial⟩

theorem a30957 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0773.g30957 ⟨trivial, trivial, trivial⟩

theorem a30958 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0773.g30958 ⟨trivial, a30957, trivial⟩

theorem a30959 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0773.g30959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30960 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0774.g30960 ⟨a30959, a30958, trivial, trivial⟩

theorem a30961 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30961 ⟨trivial, trivial, trivial, trivial⟩

theorem a30962 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0774.g30962 ⟨a30961, trivial, a30960, trivial⟩

theorem a30963 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0774.g30963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30964 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0774.g30964 ⟨a30963, trivial, trivial⟩

theorem a30965 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30965 ⟨trivial, a30964, trivial⟩

theorem a30966 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0774.g30966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30967 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0774.g30967 ⟨a30966, a30965, trivial, trivial⟩

theorem a30968 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30968 ⟨trivial, a30967, trivial⟩

theorem a30969 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0774.g30969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30970 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0774.g30970 ⟨a30969, a30968, a30962, trivial⟩

theorem a30971 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30971 ⟨trivial, trivial, trivial, trivial⟩

theorem a30972 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30972 ⟨trivial, trivial, trivial, trivial⟩

theorem a30973 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0774.g30973 ⟨a30972, a30971, trivial⟩

theorem a30974 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30974 ⟨trivial, trivial, trivial, trivial⟩

theorem a30975 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0774.g30975 ⟨a30974, a30973, trivial⟩

theorem a30976 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30976 ⟨trivial, a30975, trivial⟩

theorem a30977 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0774.g30977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30978 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30978 ⟨trivial, a30977, trivial⟩

theorem a30979 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30979 ⟨trivial, a30978, trivial⟩

theorem a30980 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0774.g30980 ⟨trivial, trivial, trivial⟩

theorem a30981 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0774.g30981 ⟨trivial, trivial, a30980, trivial⟩

theorem a30982 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30982 ⟨trivial, a30981, trivial⟩

theorem a30983 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30983 ⟨trivial, trivial, trivial, trivial⟩

theorem a30984 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0774.g30984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a30983, trivial⟩

theorem a30985 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0774.g30985 ⟨a30984, a30982, trivial, trivial, trivial, a30979, trivial⟩

theorem a30986 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0774.g30986 ⟨a30985, a30976, trivial, trivial⟩

theorem a30987 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30987 ⟨trivial, trivial, trivial, trivial⟩

theorem a30988 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30988 ⟨trivial, a30987, trivial⟩

theorem a30989 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0774.g30989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30990 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0774.g30990 ⟨a30989, a30988, trivial, trivial, trivial⟩

theorem a30991 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30991 ⟨trivial, a30990, trivial⟩

theorem a30992 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0774.g30992 ⟨a30991, trivial⟩

theorem a30993 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30993 ⟨trivial, trivial, trivial, trivial⟩

theorem a30994 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0774.g30994 ⟨trivial, trivial, trivial, trivial⟩

theorem a30995 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30995 ⟨trivial, a30994, trivial⟩

theorem a30996 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0774.g30996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30997 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0774.g30997 ⟨a30996, a30995, trivial, trivial, trivial⟩

theorem a30998 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0774.g30998 ⟨trivial, a30997, trivial⟩

theorem a30999 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0774.g30999 ⟨trivial, a30998, a30993, trivial⟩

theorem a31000 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0775.g31000 ⟨a30999, a30992, a30986, trivial⟩

theorem a31001 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31002 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0775.g31002 ⟨a31001, trivial, trivial⟩

theorem a31003 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31004 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0775.g31004 ⟨a31003, trivial, trivial⟩

theorem a31005 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31005 ⟨trivial, a31004, trivial⟩

theorem a31006 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0775.g31006 ⟨trivial, a31005, trivial, a31002, trivial⟩

theorem a31007 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0775.g31007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31008 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0775.g31008 ⟨a31007, trivial, trivial, trivial, trivial⟩

theorem a31009 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0775.g31009 ⟨trivial, trivial, trivial, trivial, a31008, trivial⟩

theorem a31010 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0775.g31010 ⟨a31009, trivial, trivial, trivial, trivial⟩

theorem a31011 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31012 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31012 ⟨trivial, a31011, trivial⟩

theorem a31013 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0775.g31013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31014 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0775.g31014 ⟨a31013, a31012, trivial, trivial, trivial, trivial⟩

theorem a31015 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0775.g31015 ⟨a31014, trivial, a31010, trivial⟩

theorem a31016 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31017 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0775.g31017 ⟨a31016, trivial, trivial, trivial⟩

theorem a31018 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31019 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31019 ⟨trivial, a31018, trivial⟩

theorem a31020 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31020 ⟨trivial, a31019, trivial⟩

theorem a31021 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0775.g31021 ⟨trivial, trivial, trivial, a31020, trivial⟩

theorem a31022 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0775.g31022 ⟨a31021, a31017, trivial⟩

theorem a31023 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0775.g31023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31024 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0775.g31024 ⟨a31023, trivial, trivial, trivial⟩

theorem a31025 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0775.g31025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31026 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31026 ⟨trivial, a31025, trivial⟩

theorem a31027 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0775.g31027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31028 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0775.g31028 ⟨a31027, a31026, trivial, trivial, trivial, a31024, trivial⟩

theorem a31029 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0775.g31029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31030 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0775.g31030 ⟨a31029, trivial, a31028, trivial⟩

theorem a31031 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0775.g31031 ⟨trivial, trivial, trivial, trivial⟩

theorem a31032 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0775.g31032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31033 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0775.g31033 ⟨trivial, trivial, trivial, a31032, trivial⟩

theorem a31034 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0775.g31034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31035 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0775.g31035 ⟨trivial, a31034, trivial⟩

theorem a31036 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0775.g31036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31037 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0775.g31037 ⟨a31036, a31035, trivial, trivial, trivial, trivial, a31033, trivial⟩

theorem a31038 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0775.g31038 ⟨a31037, a31031, trivial, trivial, a31030, trivial⟩

theorem a31039 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0775.g31039 ⟨a31038, a31022, a31015, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
