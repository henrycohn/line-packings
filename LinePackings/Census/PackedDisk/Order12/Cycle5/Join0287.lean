module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1148
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1149
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1150
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1151
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0286

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45920 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1148.g45920 ⟨a45919, a45915, trivial, trivial⟩

theorem a45921 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1148.g45921 ⟨a45920, trivial, trivial⟩

theorem a45922 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1148.g45922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45923 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1148.g45923 ⟨a45922, trivial, trivial, trivial, trivial⟩

theorem a45924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1148.g45924 ⟨a45923, trivial, trivial⟩

theorem a45925 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45925 ⟨trivial, a45924, trivial⟩

theorem a45926 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45926 ⟨trivial, trivial, trivial, trivial⟩

theorem a45927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45927 ⟨trivial, a45926, trivial⟩

theorem a45928 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45928 ⟨trivial, a45927, trivial⟩

theorem a45929 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1148.g45929 ⟨trivial, a45928, trivial, trivial⟩

theorem a45930 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45930 ⟨trivial, a45929, trivial⟩

theorem a45931 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1148.g45931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45932 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1148.g45932 ⟨a45931, a45930, trivial, trivial, trivial, trivial, trivial⟩

theorem a45933 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1148.g45933 ⟨a45932, a45925, a45921, trivial⟩

theorem a45934 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45934 ⟨trivial, trivial, trivial, trivial⟩

theorem a45935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1148.g45935 ⟨trivial, trivial, trivial⟩

theorem a45936 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45936 ⟨trivial, trivial, trivial, trivial⟩

theorem a45937 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45937 ⟨trivial, a45936, trivial⟩

theorem a45938 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45938 ⟨trivial, a45937, trivial⟩

theorem a45939 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45939 ⟨trivial, trivial, trivial, trivial⟩

theorem a45940 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1148.g45940 ⟨trivial, trivial, a45939, trivial, trivial, trivial, trivial, trivial⟩

theorem a45941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1148.g45941 ⟨a45940, a45938, trivial, trivial, a45935, trivial⟩

theorem a45942 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1148.g45942 ⟨a45941, trivial, trivial⟩

theorem a45943 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1148.g45943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1148.g45944 ⟨a45943, trivial, trivial⟩

theorem a45945 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45945 ⟨trivial, a45944, trivial⟩

theorem a45946 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45946 ⟨trivial, trivial, trivial, trivial⟩

theorem a45947 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1148.g45947 ⟨trivial, trivial, trivial, trivial, trivial, a45946, trivial⟩

theorem a45948 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1148.g45948 ⟨a45947, a45945, a45942, trivial⟩

theorem a45949 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45949 ⟨trivial, a45948, trivial⟩

theorem a45950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1148.g45950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45951 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1148.g45951 ⟨a45950, trivial, trivial⟩

theorem a45952 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1148.g45952 ⟨trivial, trivial, trivial, a45951, trivial⟩

theorem a45953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1148.g45953 ⟨trivial, trivial, trivial, trivial⟩

theorem a45954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45954 ⟨trivial, a45953, trivial⟩

theorem a45955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45955 ⟨trivial, a45954, trivial⟩

theorem a45956 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1148.g45956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45957 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1148.g45957 ⟨a45956, a45955, trivial, trivial⟩

theorem a45958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1148.g45958 ⟨trivial, trivial, trivial⟩

theorem a45959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1148.g45959 ⟨trivial, a45958, trivial⟩

theorem a45960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1149.g45960 ⟨trivial, a45959, trivial, trivial⟩

theorem a45961 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45961 ⟨trivial, a45960, trivial⟩

theorem a45962 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1149.g45962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45963 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1149.g45963 ⟨a45962, a45961, trivial, a45957, trivial⟩

theorem a45964 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45964 ⟨trivial, a45963, trivial⟩

theorem a45965 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1149.g45965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45966 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45966 ⟨trivial, a45965, trivial⟩

theorem a45967 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1149.g45967 ⟨trivial, a45966, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45968 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1149.g45968 ⟨a45967, a45964, trivial, trivial, trivial, trivial, a45952, trivial⟩

theorem a45969 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1149.g45969 ⟨a45968, a45949, a45934, a45933, trivial⟩

theorem a45970 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1149.g45970 ⟨trivial, trivial, trivial⟩

theorem a45971 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1149.g45971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45972 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1149.g45972 ⟨a45971, trivial, trivial⟩

theorem a45973 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45973 ⟨trivial, a45972, trivial⟩

theorem a45974 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1149.g45974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1149.g45975 ⟨a45974, a45973, trivial, trivial, trivial⟩

theorem a45976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1149.g45976 ⟨a45975, trivial, trivial⟩

theorem a45977 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1149.g45977 ⟨trivial, trivial, trivial, trivial⟩

theorem a45978 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45978 ⟨trivial, a45977, trivial⟩

theorem a45979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1149.g45979 ⟨trivial, a45978, trivial, trivial, trivial, trivial⟩

theorem a45980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1149.g45980 ⟨a45979, a45976, trivial⟩

theorem a45981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1149.g45981 ⟨trivial, trivial, trivial, trivial⟩

theorem a45982 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1149.g45982 ⟨trivial, trivial, trivial, trivial⟩

theorem a45983 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1149.g45983 ⟨trivial, trivial, trivial, trivial⟩

theorem a45984 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45984 ⟨trivial, a45983, trivial⟩

theorem a45985 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1149.g45985 ⟨trivial, a45984, a45982, trivial⟩

theorem a45986 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45986 ⟨trivial, a45985, trivial⟩

theorem a45987 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1149.g45987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45988 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1149.g45988 ⟨a45987, a45986, trivial, trivial, a45981, trivial⟩

theorem a45989 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1149.g45989 ⟨a45988, a45980, trivial⟩

theorem a45990 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45990 ⟨trivial, a45989, trivial⟩

theorem a45991 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1149.g45991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45992 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1149.g45992 ⟨a45991, a45990, a45970, trivial⟩

theorem a45993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1149.g45993 ⟨trivial, trivial, trivial⟩

theorem a45994 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1149.g45994 ⟨trivial, trivial, a45993, trivial⟩

theorem a45995 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1149.g45995 ⟨trivial, trivial, trivial, trivial⟩

theorem a45996 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45996 ⟨trivial, a45995, trivial⟩

theorem a45997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1149.g45997 ⟨trivial, a45996, trivial, trivial, trivial, trivial, trivial⟩

theorem a45998 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1149.g45998 ⟨a45997, a45994, trivial⟩

theorem a45999 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1149.g45999 ⟨trivial, a45998, trivial⟩

theorem a46000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1150.g46000 ⟨trivial, trivial, trivial, trivial⟩

theorem a46001 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46001 ⟨trivial, a46000, trivial⟩

theorem a46002 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1150.g46002 ⟨trivial, a46001, trivial, trivial⟩

theorem a46003 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46003 ⟨trivial, a46002, trivial⟩

theorem a46004 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1150.g46004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46005 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1150.g46005 ⟨a46004, a46003, trivial, trivial, trivial, trivial, trivial⟩

theorem a46006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1150.g46006 ⟨a46005, a45999, trivial, trivial⟩

theorem a46007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1150.g46007 ⟨a46006, trivial, trivial⟩

theorem a46008 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1150.g46008 ⟨trivial, trivial, trivial⟩

theorem a46009 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46009 ⟨trivial, a46008, trivial⟩

theorem a46010 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1150.g46010 ⟨trivial, a46009, trivial, trivial⟩

theorem a46011 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46011 ⟨trivial, a46010, trivial⟩

theorem a46012 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1150.g46012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46013 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1150.g46013 ⟨a46012, a46011, trivial, trivial, trivial, trivial⟩

theorem a46014 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1150.g46014 ⟨a46013, a46007, trivial⟩

theorem a46015 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1150.g46015 ⟨trivial, trivial, trivial⟩

theorem a46016 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46016 ⟨trivial, a46015, trivial⟩

theorem a46017 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1150.g46017 ⟨trivial, trivial, trivial, trivial⟩

theorem a46018 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46018 ⟨trivial, a46017, trivial⟩

theorem a46019 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46019 ⟨trivial, a46018, trivial⟩

theorem a46020 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1150.g46020 ⟨trivial, trivial, a46019, trivial, trivial, trivial, trivial, trivial⟩

theorem a46021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1150.g46021 ⟨a46020, a46016, trivial, trivial, trivial, trivial⟩

theorem a46022 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1150.g46022 ⟨a46021, trivial, trivial⟩

theorem a46023 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1150.g46023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1150.g46024 ⟨a46023, a46022, trivial⟩

theorem a46025 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46025 ⟨trivial, a46024, trivial⟩

theorem a46026 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1150.g46026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46027 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1150.g46027 ⟨a46026, trivial, trivial⟩

theorem a46028 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1150.g46028 ⟨trivial, trivial, a46027, trivial⟩

theorem a46029 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1150.g46029 ⟨trivial, trivial, trivial, trivial⟩

theorem a46030 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1150.g46030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1150.g46031 ⟨a46030, a46029, trivial⟩

theorem a46032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46032 ⟨trivial, a46031, trivial⟩

theorem a46033 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1150.g46033 ⟨trivial, trivial, trivial⟩

theorem a46034 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1150.g46034 ⟨trivial, a46033, trivial, trivial, trivial, trivial, trivial⟩

theorem a46035 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1150.g46035 ⟨a46034, a46032, trivial, trivial⟩

theorem a46036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1150.g46036 ⟨trivial, trivial, trivial⟩

theorem a46037 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46037 ⟨trivial, a46036, trivial⟩

theorem a46038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1150.g46038 ⟨trivial, a46037, trivial, trivial⟩

theorem a46039 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1150.g46039 ⟨trivial, a46038, trivial⟩

theorem a46040 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1151.g46040 ⟨trivial, a46039, a46035, trivial⟩

theorem a46041 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46041 ⟨trivial, a46040, trivial⟩

theorem a46042 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1151.g46042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46043 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1151.g46043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46044 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46044 ⟨trivial, a46043, trivial⟩

theorem a46045 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1151.g46045 ⟨trivial, a46044, trivial, trivial, trivial, trivial, trivial, a46042, trivial⟩

theorem a46046 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1151.g46046 ⟨a46045, a46041, trivial, trivial, trivial, a46028, trivial⟩

theorem a46047 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1151.g46047 ⟨a46046, a46025, a46014, trivial⟩

theorem a46048 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1151.g46048 ⟨trivial, trivial, trivial, trivial⟩

theorem a46049 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46049 ⟨trivial, a46048, trivial⟩

theorem a46050 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1151.g46050 ⟨a46049, a46047, trivial⟩

theorem a46051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1151.g46051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46052 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1151.g46052 ⟨a46051, trivial, trivial⟩

theorem a46053 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1151.g46053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46054 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1151.g46054 ⟨a46053, trivial, trivial, a46052, trivial⟩

theorem a46055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1151.g46055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46056 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1151.g46056 ⟨a46055, trivial, trivial⟩

theorem a46057 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1151.g46057 ⟨trivial, trivial, trivial, a46056, trivial⟩

theorem a46058 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46058 ⟨trivial, a46057, trivial⟩

theorem a46059 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1151.g46059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46060 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46060 ⟨trivial, a46059, trivial⟩

theorem a46061 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1151.g46061 ⟨trivial, a46060, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46062 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1151.g46062 ⟨a46061, a46058, trivial, trivial, a46054, trivial⟩

theorem a46063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1151.g46063 ⟨trivial, trivial, trivial, trivial⟩

theorem a46064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46064 ⟨trivial, a46063, trivial⟩

theorem a46065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1151.g46065 ⟨trivial, a46064, trivial, trivial⟩

theorem a46066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46066 ⟨trivial, a46065, trivial⟩

theorem a46067 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1151.g46067 ⟨a46066, trivial⟩

theorem a46068 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1151.g46068 ⟨trivial, a46067, trivial, trivial⟩

theorem a46069 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46069 ⟨trivial, a46068, trivial⟩

theorem a46070 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1151.g46070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46071 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1151.g46071 ⟨a46070, trivial, trivial, trivial⟩

theorem a46072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1151.g46072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1151.g46073 ⟨a46072, trivial, trivial⟩

theorem a46074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46074 ⟨trivial, a46073, trivial⟩

theorem a46075 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46075 ⟨trivial, a46074, trivial⟩

theorem a46076 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1151.g46076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1151.g46077 ⟨a46076, a46075, trivial, trivial⟩

theorem a46078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1151.g46078 ⟨trivial, a46077, trivial⟩

theorem a46079 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1151.g46079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
