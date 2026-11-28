module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0648
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0649
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0650
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0651
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0161

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25920 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25920 ⟨trivial, trivial, trivial, trivial⟩

theorem a25921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0648.g25921 ⟨trivial, trivial, trivial⟩

theorem a25922 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0648.g25922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25923 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0648.g25923 ⟨a25922, a25921, a25920, trivial⟩

theorem a25924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0648.g25924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25925 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0648.g25925 ⟨trivial, trivial, trivial, trivial, trivial, a25924, trivial⟩

theorem a25926 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0648.g25926 ⟨a25925, a25923, trivial⟩

theorem a25927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25927 ⟨trivial, a25926, trivial⟩

theorem a25928 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25928 ⟨trivial, trivial, trivial, trivial⟩

theorem a25929 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0648.g25929 ⟨trivial, trivial, a25928, trivial⟩

theorem a25930 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25930 ⟨trivial, trivial, trivial, trivial⟩

theorem a25931 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25931 ⟨trivial, trivial, trivial, trivial⟩

theorem a25932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0648.g25932 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0648.g25933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25934 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25934 ⟨trivial, a25933, trivial⟩

theorem a25935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0648.g25935 ⟨trivial, a25934, a25932, trivial⟩

theorem a25936 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0648.g25936 ⟨a25935, trivial⟩

theorem a25937 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0648.g25937 ⟨trivial, a25936, a25931, trivial⟩

theorem a25938 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0648.g25938 ⟨trivial, trivial, a25937, trivial⟩

theorem a25939 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0648.g25939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25940 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25940 ⟨trivial, a25939, trivial⟩

theorem a25941 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25941 ⟨trivial, a25940, trivial⟩

theorem a25942 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0648.g25942 ⟨trivial, a25941, trivial, trivial⟩

theorem a25943 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25943 ⟨trivial, trivial, trivial, trivial⟩

theorem a25944 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0648.g25944 ⟨trivial, trivial, a25943, trivial⟩

theorem a25945 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25945 ⟨trivial, a25944, trivial⟩

theorem a25946 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0648.g25946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25947 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0648.g25947 ⟨a25946, a25945, a25942, a25938, a25930, trivial, trivial, a25929, trivial⟩

theorem a25948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0648.g25948 ⟨a25947, a25927, a25919, trivial, trivial, a25904, trivial⟩

theorem a25949 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0648.g25949 ⟨a25948, trivial, trivial⟩

theorem a25950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25950 ⟨trivial, trivial, trivial, trivial⟩

theorem a25951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0648.g25951 ⟨trivial, trivial, a25950, trivial⟩

theorem a25952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0648.g25952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0648.g25953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0648.g25954 ⟨a25953, a25952, trivial⟩

theorem a25955 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25955 ⟨trivial, a25954, trivial⟩

theorem a25956 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25956 ⟨trivial, a25955, trivial⟩

theorem a25957 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0648.g25957 ⟨trivial, a25956, trivial⟩

theorem a25958 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0648.g25958 ⟨trivial, trivial, trivial, trivial⟩

theorem a25959 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0648.g25959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25960 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0649.g25960 ⟨a25959, a25958, trivial⟩

theorem a25961 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0649.g25961 ⟨a25960, trivial⟩

theorem a25962 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0649.g25962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0649.g25963 ⟨trivial, trivial, trivial, trivial⟩

theorem a25964 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25964 ⟨trivial, a25963, trivial⟩

theorem a25965 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25965 ⟨trivial, a25964, trivial⟩

theorem a25966 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25966 ⟨trivial, a25965, trivial⟩

theorem a25967 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 478 Block0649.g25967 ⟨trivial, trivial, trivial, a25966, trivial, trivial, trivial, trivial, a25962, trivial⟩

theorem a25968 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0649.g25968 ⟨a25967, a25961, a25957, trivial, trivial, a25951, trivial⟩

theorem a25969 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0649.g25969 ⟨a25968, trivial, trivial⟩

theorem a25970 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25970 ⟨trivial, a25969, trivial⟩

theorem a25971 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0649.g25971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25972 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0649.g25972 ⟨a25971, trivial, trivial, trivial⟩

theorem a25973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0649.g25973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0649.g25974 ⟨a25973, a25972, trivial⟩

theorem a25975 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25975 ⟨trivial, a25974, trivial⟩

theorem a25976 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0649.g25976 ⟨trivial, trivial, trivial, trivial⟩

theorem a25977 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0649.g25977 ⟨trivial, trivial, trivial, trivial⟩

theorem a25978 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0649.g25978 ⟨trivial, trivial, a25977, trivial⟩

theorem a25979 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25979 ⟨trivial, a25978, trivial⟩

theorem a25980 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0649.g25980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25981 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 55 Block0649.g25981 ⟨a25980, a25979, trivial, trivial, a25976, trivial, trivial, trivial, trivial⟩

theorem a25982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0649.g25982 ⟨a25981, a25975, trivial, trivial⟩

theorem a25983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0649.g25983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25984 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0649.g25984 ⟨a25983, trivial, trivial⟩

theorem a25985 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25985 ⟨trivial, a25984, trivial⟩

theorem a25986 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0649.g25986 ⟨trivial, a25985, trivial, trivial⟩

theorem a25987 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0649.g25987 ⟨trivial, trivial, trivial, trivial⟩

theorem a25988 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0649.g25988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25989 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0649.g25989 ⟨a25988, a25987, trivial⟩

theorem a25990 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25990 ⟨trivial, a25989, trivial⟩

theorem a25991 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0649.g25991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25992 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0649.g25992 ⟨a25991, a25990, trivial, trivial⟩

theorem a25993 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25993 ⟨trivial, a25992, trivial⟩

theorem a25994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0649.g25994 ⟨trivial, trivial, trivial, trivial⟩

theorem a25995 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25995 ⟨trivial, a25994, trivial⟩

theorem a25996 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0649.g25996 ⟨trivial, a25995, trivial, trivial, trivial⟩

theorem a25997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0649.g25997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25998 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0649.g25998 ⟨trivial, a25997, trivial⟩

theorem a25999 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0649.g25999 ⟨trivial, a25998, trivial, trivial⟩

theorem a26000 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0650.g26000 ⟨trivial, trivial, a25999, trivial⟩

theorem a26001 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26001 ⟨trivial, trivial, trivial, trivial⟩

theorem a26002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26002 ⟨trivial, trivial, trivial, trivial⟩

theorem a26003 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26003 ⟨trivial, a26002, trivial⟩

theorem a26004 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0650.g26004 ⟨trivial, a26003, trivial, trivial, trivial⟩

theorem a26005 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26005 ⟨trivial, a26004, trivial⟩

theorem a26006 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0650.g26006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26007 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0650.g26007 ⟨a26006, a26005, a26001, a26000, trivial, trivial, trivial, a25996, trivial⟩

theorem a26008 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0650.g26008 ⟨a26007, a25993, a25986, trivial, trivial, a25982, trivial⟩

theorem a26009 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0650.g26009 ⟨a26008, a25970, a25949, trivial⟩

theorem a26010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0650.g26010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26011 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0650.g26011 ⟨a26010, trivial, trivial⟩

theorem a26012 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0650.g26012 ⟨trivial, trivial, a26011, trivial⟩

theorem a26013 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26013 ⟨trivial, a26012, trivial⟩

theorem a26014 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0650.g26014 ⟨a26013, a26009, trivial⟩

theorem a26015 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26015 ⟨trivial, trivial, trivial, trivial⟩

theorem a26016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26016 ⟨trivial, a26015, trivial⟩

theorem a26017 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0650.g26017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26018 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26018 ⟨trivial, trivial, trivial, trivial⟩

theorem a26019 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26019 ⟨trivial, a26018, trivial⟩

theorem a26020 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26020 ⟨trivial, a26019, trivial⟩

theorem a26021 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0650.g26021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26022 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0650.g26022 ⟨a26021, a26020, trivial, a26017, trivial, trivial, a26016, trivial⟩

theorem a26023 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0650.g26023 ⟨a26022, trivial, trivial⟩

theorem a26024 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0650.g26024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26025 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0650.g26025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0650.g26026 ⟨a26025, trivial, trivial⟩

theorem a26027 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26027 ⟨trivial, a26026, trivial⟩

theorem a26028 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26028 ⟨trivial, trivial, trivial, trivial⟩

theorem a26029 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0650.g26029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a26028, trivial⟩

theorem a26030 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0650.g26030 ⟨a26029, a26027, a26024, a26023, trivial⟩

theorem a26031 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0650.g26031 ⟨trivial, trivial, trivial⟩

theorem a26032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26032 ⟨trivial, trivial, trivial, trivial⟩

theorem a26033 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26033 ⟨trivial, a26032, trivial⟩

theorem a26034 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0650.g26034 ⟨trivial, trivial, a26033, trivial⟩

theorem a26035 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26035 ⟨trivial, trivial, trivial, trivial⟩

theorem a26036 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26036 ⟨trivial, a26035, trivial⟩

theorem a26037 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0650.g26037 ⟨trivial, a26036, trivial⟩

theorem a26038 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0650.g26038 ⟨trivial, a26037, a26034, a26031, trivial⟩

theorem a26039 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0650.g26039 ⟨trivial, trivial, trivial, trivial⟩

theorem a26040 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0651.g26040 ⟨trivial, trivial, a26039, trivial⟩

theorem a26041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0651.g26041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0651.g26042 ⟨trivial, trivial, trivial⟩

theorem a26043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0651.g26043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26044 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0651.g26044 ⟨a26043, a26042, a26041, trivial⟩

theorem a26045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0651.g26045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26046 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0651.g26046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26047 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0651.g26047 ⟨a26046, trivial, trivial, trivial, trivial, a26045, trivial⟩

theorem a26048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0651.g26048 ⟨a26047, a26044, trivial⟩

theorem a26049 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26049 ⟨trivial, a26048, trivial⟩

theorem a26050 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0651.g26050 ⟨trivial, trivial, trivial, trivial⟩

theorem a26051 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26051 ⟨trivial, a26050, trivial⟩

theorem a26052 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0651.g26052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26053 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0651.g26053 ⟨trivial, trivial, trivial, trivial⟩

theorem a26054 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0651.g26054 ⟨trivial, trivial, a26053, trivial⟩

theorem a26055 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26055 ⟨trivial, a26054, trivial⟩

theorem a26056 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0651.g26056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26057 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0651.g26057 ⟨a26056, a26055, trivial, a26052, trivial, trivial, a26051, trivial⟩

theorem a26058 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0651.g26058 ⟨a26057, a26049, trivial, trivial⟩

theorem a26059 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0651.g26059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26060 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0651.g26060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26061 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0651.g26061 ⟨a26060, trivial, a26059, trivial⟩

theorem a26062 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0651.g26062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0651.g26063 ⟨a26062, a26061, trivial⟩

theorem a26064 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26064 ⟨trivial, a26063, trivial⟩

theorem a26065 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0651.g26065 ⟨trivial, trivial, trivial, trivial⟩

theorem a26066 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26066 ⟨trivial, a26065, trivial⟩

theorem a26067 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0651.g26067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26068 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0651.g26068 ⟨a26067, a26066, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26069 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0651.g26069 ⟨a26068, a26064, trivial, trivial⟩

theorem a26070 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26070 ⟨trivial, a26069, trivial⟩

theorem a26071 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0651.g26071 ⟨trivial, trivial, trivial⟩

theorem a26072 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26072 ⟨trivial, a26071, trivial⟩

theorem a26073 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0651.g26073 ⟨trivial, a26072, trivial, trivial, trivial⟩

theorem a26074 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0651.g26074 ⟨trivial, trivial, trivial, trivial⟩

theorem a26075 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26075 ⟨trivial, a26074, trivial⟩

theorem a26076 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0651.g26076 ⟨trivial, a26075, trivial, trivial, trivial⟩

theorem a26077 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0651.g26077 ⟨trivial, a26076, trivial⟩

theorem a26078 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0651.g26078 ⟨trivial, a26077, trivial, trivial, trivial, trivial, a26073, trivial⟩

theorem a26079 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0651.g26079 ⟨a26078, a26070, trivial, a26058, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
