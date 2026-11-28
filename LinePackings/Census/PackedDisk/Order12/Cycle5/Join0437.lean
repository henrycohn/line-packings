module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1748
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1749
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1750
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1751
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0436

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69920 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1748.g69920 ⟨trivial, a69919, trivial, trivial, trivial, trivial⟩

theorem a69921 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1748.g69921 ⟨trivial, trivial, a69920, trivial⟩

theorem a69922 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1748.g69922 ⟨a69921, trivial⟩

theorem a69923 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1748.g69923 ⟨trivial, a69922, a69916, trivial, trivial, trivial⟩

theorem a69924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1748.g69924 ⟨a69923, trivial, a69914, trivial⟩

theorem a69925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1748.g69925 ⟨a69924, trivial⟩

theorem a69926 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1748.g69926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69927 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1748.g69927 ⟨trivial, trivial, a69926, trivial⟩

theorem a69928 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69928 ⟨trivial, a69927, trivial⟩

theorem a69929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1748.g69929 ⟨trivial, a69928, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69930 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1748.g69930 ⟨a69929, trivial, trivial⟩

theorem a69931 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69931 ⟨trivial, a69930, trivial⟩

theorem a69932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1748.g69932 ⟨trivial, trivial, trivial, trivial⟩

theorem a69933 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69933 ⟨trivial, a69932, trivial⟩

theorem a69934 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1748.g69934 ⟨trivial, a69933, trivial, trivial⟩

theorem a69935 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69935 ⟨trivial, a69934, trivial⟩

theorem a69936 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1748.g69936 ⟨trivial, a69935, trivial, trivial, trivial, trivial, trivial⟩

theorem a69937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1748.g69937 ⟨a69936, a69931, trivial, trivial⟩

theorem a69938 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1748.g69938 ⟨a69937, a69925, trivial⟩

theorem a69939 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1748.g69939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69940 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1748.g69940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1748.g69941 ⟨a69940, trivial, a69939, trivial⟩

theorem a69942 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1748.g69942 ⟨trivial, trivial, trivial⟩

theorem a69943 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69943 ⟨trivial, a69942, trivial⟩

theorem a69944 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1748.g69944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1748.g69945 ⟨a69944, a69943, trivial, trivial, trivial, trivial⟩

theorem a69946 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1748.g69946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69947 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1748.g69947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a69946, trivial⟩

theorem a69948 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1748.g69948 ⟨a69947, trivial, a69945, trivial⟩

theorem a69949 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69949 ⟨trivial, a69948, trivial⟩

theorem a69950 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69950 ⟨trivial, a69949, trivial⟩

theorem a69951 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1748.g69951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1748.g69952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69953 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1748.g69953 ⟨trivial, trivial, trivial, a69952, trivial⟩

theorem a69954 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69954 ⟨trivial, a69953, trivial⟩

theorem a69955 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69955 ⟨trivial, a69954, trivial⟩

theorem a69956 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1748.g69956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69957 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1748.g69957 ⟨trivial, trivial, a69956, trivial⟩

theorem a69958 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1748.g69958 ⟨trivial, a69957, trivial⟩

theorem a69959 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1748.g69959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69960 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1749.g69960 ⟨a69959, a69958, a69955, trivial, trivial, trivial, trivial, a69951, trivial⟩

theorem a69961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1749.g69961 ⟨a69960, a69950, trivial, trivial, trivial, a69941, trivial⟩

theorem a69962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1749.g69962 ⟨a69961, trivial, trivial⟩

theorem a69963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1749.g69963 ⟨trivial, trivial, trivial, trivial⟩

theorem a69964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69964 ⟨trivial, a69963, trivial⟩

theorem a69965 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1749.g69965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1749.g69966 ⟨a69965, a69964, trivial, trivial⟩

theorem a69967 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1749.g69967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69968 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1749.g69968 ⟨a69967, trivial, trivial⟩

theorem a69969 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69969 ⟨trivial, a69968, trivial⟩

theorem a69970 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1749.g69970 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69971 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1749.g69971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69972 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69972 ⟨trivial, a69971, trivial⟩

theorem a69973 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69973 ⟨trivial, a69972, trivial⟩

theorem a69974 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block1749.g69974 ⟨trivial, trivial, a69973, trivial, trivial, trivial, trivial, a69970, trivial⟩

theorem a69975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1749.g69975 ⟨a69974, a69969, trivial, trivial, a69966, trivial⟩

theorem a69976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1749.g69976 ⟨a69975, a69962, trivial⟩

theorem a69977 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1749.g69977 ⟨trivial, trivial, trivial⟩

theorem a69978 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69978 ⟨trivial, a69977, trivial⟩

theorem a69979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1749.g69979 ⟨a69978, a69976, trivial⟩

theorem a69980 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1749.g69980 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69981 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1749.g69981 ⟨trivial, trivial, a69980, trivial⟩

theorem a69982 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1749.g69982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69983 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1749.g69983 ⟨a69982, a69981, trivial, trivial, trivial, trivial, trivial⟩

theorem a69984 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1749.g69984 ⟨a69983, trivial, trivial⟩

theorem a69985 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1749.g69985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69986 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1749.g69986 ⟨a69985, a69984, trivial⟩

theorem a69987 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1749.g69987 ⟨trivial, trivial, trivial, trivial⟩

theorem a69988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1749.g69988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69989 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1749.g69989 ⟨a69988, trivial, trivial⟩

theorem a69990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1749.g69990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1749.g69991 ⟨a69990, trivial, trivial⟩

theorem a69992 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69992 ⟨trivial, a69991, trivial⟩

theorem a69993 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1749.g69993 ⟨trivial, trivial, trivial, trivial⟩

theorem a69994 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69994 ⟨trivial, a69993, trivial⟩

theorem a69995 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1749.g69995 ⟨trivial, a69994, trivial, trivial, trivial, trivial, trivial⟩

theorem a69996 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1749.g69996 ⟨a69995, a69992, a69989, trivial⟩

theorem a69997 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1749.g69997 ⟨trivial, a69996, trivial⟩

theorem a69998 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1749.g69998 ⟨trivial, trivial, trivial, trivial⟩

theorem a69999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1749.g69999 ⟨trivial, trivial, trivial, trivial⟩

theorem a70000 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70000 ⟨trivial, a69999, trivial⟩

theorem a70001 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1750.g70001 ⟨trivial, a70000, trivial, a69998, trivial⟩

theorem a70002 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70002 ⟨trivial, a70001, trivial⟩

theorem a70003 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1750.g70003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70004 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1750.g70004 ⟨a70003, a70002, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70005 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1750.g70005 ⟨a70004, a69997, a69987, trivial, trivial, a69986, trivial⟩

theorem a70006 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1750.g70006 ⟨a70005, a69979, a69938, trivial⟩

theorem a70007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1750.g70007 ⟨trivial, trivial, trivial, trivial⟩

theorem a70008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1750.g70008 ⟨a70007, trivial⟩

theorem a70009 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70009 ⟨trivial, a70008, trivial⟩

theorem a70010 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70010 ⟨trivial, a70009, trivial⟩

theorem a70011 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1750.g70011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70012 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1750.g70012 ⟨a70011, a70010, trivial, trivial⟩

theorem a70013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1750.g70013 ⟨a70012, trivial, trivial⟩

theorem a70014 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1750.g70014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70015 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1750.g70015 ⟨a70014, a70013, trivial⟩

theorem a70016 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1750.g70016 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1750.g70017 ⟨a70016, a70015, trivial⟩

theorem a70018 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1750.g70018 ⟨trivial, trivial, trivial, trivial⟩

theorem a70019 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1750.g70019 ⟨a70018, trivial, a70017, trivial⟩

theorem a70020 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1750.g70020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1750.g70021 ⟨a70020, trivial⟩

theorem a70022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1750.g70022 ⟨trivial, trivial, trivial, trivial⟩

theorem a70023 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1750.g70023 ⟨a70022, trivial⟩

theorem a70024 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1750.g70024 ⟨trivial, a70023, a70021, trivial⟩

theorem a70025 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1750.g70025 ⟨trivial, trivial, trivial, trivial⟩

theorem a70026 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1750.g70026 ⟨a70025, trivial⟩

theorem a70027 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70027 ⟨trivial, a70026, trivial⟩

theorem a70028 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1750.g70028 ⟨trivial, a70027, a70024, trivial⟩

theorem a70029 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1750.g70029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70030 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1750.g70030 ⟨a70029, trivial, trivial, trivial⟩

theorem a70031 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1750.g70031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1750.g70032 ⟨a70031, trivial, trivial, trivial⟩

theorem a70033 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1750.g70033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70034 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1750.g70034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70035 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70035 ⟨trivial, a70034, trivial⟩

theorem a70036 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1750.g70036 ⟨trivial, a70035, trivial, trivial, trivial, trivial, a70033, trivial⟩

theorem a70037 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1750.g70037 ⟨a70036, trivial, a70032, trivial⟩

theorem a70038 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1750.g70038 ⟨trivial, a70037, trivial⟩

theorem a70039 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1750.g70039 ⟨trivial, a70038, a70030, trivial⟩

theorem a70040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70040 ⟨trivial, trivial, trivial, trivial⟩

theorem a70041 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1751.g70041 ⟨trivial, trivial, a70040, trivial⟩

theorem a70042 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1751.g70042 ⟨trivial, trivial, a70041, trivial⟩

theorem a70043 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70043 ⟨trivial, trivial, trivial, trivial⟩

theorem a70044 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1751.g70044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70045 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1751.g70045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70046 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1751.g70046 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70047 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70047 ⟨trivial, a70046, trivial⟩

theorem a70048 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1751.g70048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70049 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1751.g70049 ⟨a70048, a70047, trivial, a70045, trivial⟩

theorem a70050 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1751.g70050 ⟨a70049, trivial⟩

theorem a70051 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1751.g70051 ⟨trivial, a70050, a70044, trivial⟩

theorem a70052 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70052 ⟨trivial, trivial, trivial, trivial⟩

theorem a70053 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1751.g70053 ⟨trivial, trivial, a70052, trivial⟩

theorem a70054 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70054 ⟨trivial, a70053, trivial⟩

theorem a70055 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1751.g70055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70056 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1751.g70056 ⟨a70055, a70054, a70051, a70043, trivial, trivial, a70042, trivial⟩

theorem a70057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1751.g70057 ⟨a70056, a70039, a70028, trivial, trivial⟩

theorem a70058 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1751.g70058 ⟨a70057, trivial, trivial⟩

theorem a70059 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70059 ⟨trivial, trivial, trivial, trivial⟩

theorem a70060 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70060 ⟨trivial, a70059, trivial⟩

theorem a70061 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1751.g70061 ⟨trivial, a70060, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70062 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1751.g70062 ⟨a70061, trivial, trivial⟩

theorem a70063 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70063 ⟨trivial, trivial, trivial, trivial⟩

theorem a70064 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70064 ⟨trivial, a70063, trivial⟩

theorem a70065 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1751.g70065 ⟨trivial, a70064, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70066 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1751.g70066 ⟨a70065, trivial, trivial⟩

theorem a70067 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70067 ⟨trivial, a70066, trivial⟩

theorem a70068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70068 ⟨trivial, trivial, trivial, trivial⟩

theorem a70069 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70069 ⟨trivial, a70068, trivial⟩

theorem a70070 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1751.g70070 ⟨trivial, a70069, trivial, trivial⟩

theorem a70071 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1751.g70071 ⟨trivial, trivial, trivial, trivial⟩

theorem a70072 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1751.g70072 ⟨trivial, trivial, a70071, trivial⟩

theorem a70073 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1751.g70073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70074 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70074 ⟨trivial, a70073, trivial⟩

theorem a70075 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1751.g70075 ⟨trivial, a70074, trivial, trivial, trivial⟩

theorem a70076 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1751.g70076 ⟨trivial, a70075, trivial⟩

theorem a70077 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1751.g70077 ⟨trivial, a70076, trivial, trivial⟩

theorem a70078 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1751.g70078 ⟨trivial, trivial, trivial⟩

theorem a70079 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1751.g70079 ⟨trivial, a70078, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
