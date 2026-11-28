module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2048
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2049
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2050
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2051
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0511

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81920 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2048.g81920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81921 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2048.g81921 ⟨a81920, a81919, trivial⟩

theorem a81922 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81922 ⟨trivial, a81921, trivial⟩

theorem a81923 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2048.g81923 ⟨trivial, trivial, trivial, trivial⟩

theorem a81924 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2048.g81924 ⟨trivial, trivial, a81923, trivial⟩

theorem a81925 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81925 ⟨trivial, a81924, trivial⟩

theorem a81926 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2048.g81926 ⟨trivial, a81925, trivial, trivial, trivial, trivial, trivial⟩

theorem a81927 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2048.g81927 ⟨a81926, a81922, trivial, trivial⟩

theorem a81928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2048.g81928 ⟨trivial, trivial, trivial, trivial⟩

theorem a81929 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2048.g81929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81930 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2048.g81930 ⟨a81929, a81928, trivial, trivial⟩

theorem a81931 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2048.g81931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2048.g81932 ⟨a81931, trivial, a81930, trivial⟩

theorem a81933 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81933 ⟨trivial, a81932, trivial⟩

theorem a81934 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2048.g81934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81935 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81935 ⟨trivial, a81934, trivial⟩

theorem a81936 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2048.g81936 ⟨trivial, a81935, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81937 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2048.g81937 ⟨a81936, a81933, trivial, trivial, trivial⟩

theorem a81938 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2048.g81938 ⟨a81937, trivial⟩

theorem a81939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2048.g81939 ⟨trivial, trivial, trivial⟩

theorem a81940 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2048.g81940 ⟨trivial, trivial, a81939, trivial⟩

theorem a81941 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2048.g81941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2048.g81942 ⟨a81941, trivial, trivial, trivial, trivial⟩

theorem a81943 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2048.g81943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81944 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2048.g81944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81943, trivial⟩

theorem a81945 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2048.g81945 ⟨a81944, trivial, trivial, trivial, trivial⟩

theorem a81946 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81946 ⟨trivial, a81945, trivial⟩

theorem a81947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2048.g81947 ⟨trivial, a81946, a81942, trivial⟩

theorem a81948 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2048.g81948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2048.g81949 ⟨a81948, trivial, trivial, trivial, trivial⟩

theorem a81950 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2048.g81950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81951 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2048.g81951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81952 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81952 ⟨trivial, a81951, trivial⟩

theorem a81953 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2048.g81953 ⟨trivial, a81952, a81950, trivial⟩

theorem a81954 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2048.g81954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81955 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2048.g81955 ⟨trivial, a81954, trivial⟩

theorem a81956 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2048.g81956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81957 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2048.g81957 ⟨a81956, a81955, a81953, trivial, trivial, trivial, trivial, a81949, trivial⟩

theorem a81958 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2048.g81958 ⟨a81957, a81947, trivial, trivial⟩

theorem a81959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2048.g81959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81961 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81961 ⟨trivial, a81960, trivial⟩

theorem a81962 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2049.g81962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2049.g81963 ⟨a81962, a81961, a81959, trivial, trivial⟩

theorem a81964 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81965 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81965 ⟨trivial, a81964, trivial⟩

theorem a81966 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2049.g81966 ⟨trivial, a81965, trivial, trivial⟩

theorem a81967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81968 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81968 ⟨trivial, a81967, trivial⟩

theorem a81969 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2049.g81969 ⟨trivial, a81968, trivial, trivial, trivial⟩

theorem a81970 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81970 ⟨trivial, a81969, trivial⟩

theorem a81971 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2049.g81971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81972 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2049.g81972 ⟨a81971, a81970, a81966, trivial, trivial, a81963, trivial⟩

theorem a81973 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2049.g81973 ⟨a81972, trivial, a81958, trivial⟩

theorem a81974 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2049.g81974 ⟨trivial, trivial, trivial, trivial⟩

theorem a81975 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81975 ⟨trivial, a81974, trivial⟩

theorem a81976 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2049.g81976 ⟨a81975, a81973, trivial⟩

theorem a81977 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81978 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2049.g81978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81979 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2049.g81979 ⟨a81978, a81977, trivial, trivial⟩

theorem a81980 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2049.g81980 ⟨trivial, trivial, trivial, a81979, trivial⟩

theorem a81981 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81982 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81982 ⟨trivial, a81981, trivial⟩

theorem a81983 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2049.g81983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81984 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2049.g81984 ⟨a81983, a81982, trivial, trivial, trivial⟩

theorem a81985 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81986 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81986 ⟨trivial, a81985, trivial⟩

theorem a81987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2049.g81987 ⟨trivial, a81986, trivial, trivial, trivial⟩

theorem a81988 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81988 ⟨trivial, a81987, trivial⟩

theorem a81989 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2049.g81989 ⟨trivial, a81988, trivial, a81984, trivial⟩

theorem a81990 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81990 ⟨trivial, a81989, trivial⟩

theorem a81991 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2049.g81991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81992 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2049.g81992 ⟨a81991, a81990, trivial, trivial, trivial, trivial, a81980, trivial⟩

theorem a81993 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2049.g81993 ⟨a81992, a81976, a81940, trivial, trivial⟩

theorem a81994 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2049.g81994 ⟨a81993, trivial⟩

theorem a81995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81996 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2049.g81996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81997 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2049.g81997 ⟨trivial, a81996, trivial⟩

theorem a81998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2049.g81998 ⟨trivial, a81997, a81995, trivial⟩

theorem a81999 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2049.g81999 ⟨trivial, a81998, trivial, trivial⟩

theorem a82000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2050.g82000 ⟨trivial, trivial, a81999, trivial⟩

theorem a82001 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82001 ⟨trivial, a82000, trivial⟩

theorem a82002 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2050.g82002 ⟨trivial, a82001, trivial, trivial, trivial⟩

theorem a82003 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2050.g82003 ⟨a82002, trivial⟩

theorem a82004 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2050.g82004 ⟨a82003, a81994, a81938, trivial, a81927, trivial⟩

theorem a82005 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2050.g82005 ⟨a82004, a81913, trivial, a81817, trivial⟩

theorem a82006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2050.g82006 ⟨a82005, trivial, trivial⟩

theorem a82007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2050.g82007 ⟨a82006, a81792, trivial⟩

theorem a82008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2050.g82008 ⟨trivial, trivial, trivial, trivial⟩

theorem a82009 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2050.g82009 ⟨trivial, trivial, a82008, trivial⟩

theorem a82010 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2050.g82010 ⟨trivial, trivial, trivial⟩

theorem a82011 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2050.g82011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82012 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82012 ⟨trivial, a82011, trivial⟩

theorem a82013 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2050.g82013 ⟨trivial, a82012, trivial, trivial, trivial⟩

theorem a82014 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2050.g82014 ⟨trivial, trivial, a82013, trivial⟩

theorem a82015 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82015 ⟨trivial, a82014, trivial⟩

theorem a82016 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2050.g82016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82017 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block2050.g82017 ⟨a82016, a82015, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82018 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2050.g82018 ⟨a82017, a82010, trivial, trivial, a82009, trivial⟩

theorem a82019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2050.g82019 ⟨a82018, trivial, trivial⟩

theorem a82020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2050.g82020 ⟨trivial, trivial, trivial, trivial⟩

theorem a82021 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2050.g82021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82022 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2050.g82022 ⟨a82021, trivial, trivial, trivial, a82020, trivial⟩

theorem a82023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2050.g82023 ⟨a82022, a82019, trivial⟩

theorem a82024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2050.g82024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82025 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2050.g82025 ⟨a82024, trivial, trivial⟩

theorem a82026 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2050.g82026 ⟨trivial, trivial, a82025, trivial⟩

theorem a82027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2050.g82027 ⟨trivial, trivial, trivial, trivial⟩

theorem a82028 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82028 ⟨trivial, a82027, trivial⟩

theorem a82029 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2050.g82029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82030 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2050.g82030 ⟨a82029, a82028, trivial, trivial, trivial⟩

theorem a82031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2050.g82031 ⟨trivial, trivial, trivial, trivial⟩

theorem a82032 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82032 ⟨trivial, a82031, trivial⟩

theorem a82033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2050.g82033 ⟨trivial, a82032, trivial, trivial, trivial⟩

theorem a82034 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2050.g82034 ⟨trivial, a82033, trivial⟩

theorem a82035 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2050.g82035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2050.g82036 ⟨a82035, a82034, a82030, trivial⟩

theorem a82037 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2050.g82037 ⟨a82036, trivial⟩

theorem a82038 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2050.g82038 ⟨trivial, a82037, trivial, trivial⟩

theorem a82039 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2050.g82039 ⟨trivial, trivial, a82038, trivial⟩

theorem a82040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2051.g82040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2051.g82041 ⟨a82040, trivial, trivial⟩

theorem a82042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82042 ⟨trivial, a82041, trivial⟩

theorem a82043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2051.g82043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82044 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2051.g82044 ⟨a82043, a82042, trivial, trivial⟩

theorem a82045 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2051.g82045 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82046 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2051.g82046 ⟨a82045, a82044, trivial⟩

theorem a82047 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82047 ⟨trivial, a82046, trivial⟩

theorem a82048 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2051.g82048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82049 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2051.g82049 ⟨a82048, a82047, trivial, trivial⟩

theorem a82050 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2051.g82050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2051.g82051 ⟨a82050, trivial, trivial, trivial, trivial⟩

theorem a82052 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2051.g82052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82053 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2051.g82053 ⟨trivial, trivial, trivial, trivial, trivial, a82052, trivial⟩

theorem a82054 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2051.g82054 ⟨a82053, trivial, a82051, trivial⟩

theorem a82055 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2051.g82055 ⟨trivial, trivial, trivial⟩

theorem a82056 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2051.g82056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2051.g82057 ⟨trivial, trivial, trivial, a82056, trivial⟩

theorem a82058 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2051.g82058 ⟨trivial, trivial, trivial, trivial, trivial, a82057, trivial⟩

theorem a82059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2051.g82059 ⟨a82058, a82055, a82054, trivial⟩

theorem a82060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82060 ⟨trivial, a82059, trivial⟩

theorem a82061 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2051.g82061 ⟨trivial, trivial, trivial, trivial⟩

theorem a82062 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2051.g82062 ⟨trivial, trivial, trivial, trivial⟩

theorem a82063 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2051.g82063 ⟨trivial, trivial, trivial, a82062, trivial⟩

theorem a82064 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82064 ⟨trivial, a82063, trivial⟩

theorem a82065 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2051.g82065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82066 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2051.g82066 ⟨a82065, a82064, trivial, trivial, trivial, trivial, a82061, trivial⟩

theorem a82067 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2051.g82067 ⟨a82066, a82060, trivial, trivial⟩

theorem a82068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2051.g82068 ⟨trivial, trivial, trivial, trivial⟩

theorem a82069 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82069 ⟨trivial, a82068, trivial⟩

theorem a82070 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2051.g82070 ⟨trivial, a82069, trivial, trivial, trivial⟩

theorem a82071 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2051.g82071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82072 ⟨trivial, a82071, trivial⟩

theorem a82073 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2051.g82073 ⟨trivial, a82072, trivial, trivial, a82070, trivial⟩

theorem a82074 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2051.g82074 ⟨a82073, a82067, trivial⟩

theorem a82075 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82075 ⟨trivial, a82074, trivial⟩

theorem a82076 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2051.g82076 ⟨trivial, trivial, trivial, trivial⟩

theorem a82077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2051.g82077 ⟨trivial, trivial, a82076, trivial⟩

theorem a82078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2051.g82078 ⟨trivial, a82077, trivial⟩

theorem a82079 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2051.g82079 ⟨trivial, a82078, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
