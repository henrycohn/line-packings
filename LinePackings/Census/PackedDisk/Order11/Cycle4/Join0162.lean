module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0648
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0649
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0650
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0651
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0158
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0160
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0161

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a25920 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0648.g25920 ⟨a25919, a25915, trivial⟩

theorem a25921 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25921 ⟨trivial, a25920, trivial⟩

theorem a25922 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0648.g25922 ⟨trivial, trivial, trivial, trivial⟩

theorem a25923 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0648.g25923 ⟨trivial, trivial, a25922, trivial, trivial⟩

theorem a25924 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25924 ⟨trivial, a25923, trivial⟩

theorem a25925 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0648.g25925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25926 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0648.g25926 ⟨trivial, trivial, a25925, trivial⟩

theorem a25927 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25927 ⟨trivial, a25926, trivial⟩

theorem a25928 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0648.g25928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25929 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0648.g25929 ⟨a25928, a25927, trivial, trivial, trivial, trivial, trivial, a25924, trivial⟩

theorem a25930 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0648.g25930 ⟨a25929, a25921, a25902, trivial, trivial⟩

theorem a25931 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0648.g25931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25932 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0648.g25932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25933 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0648.g25933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25934 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0648.g25934 ⟨a25933, a25932, trivial⟩

theorem a25935 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0648.g25935 ⟨trivial, trivial, a25934, trivial⟩

theorem a25936 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0648.g25936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25937 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0648.g25937 ⟨trivial, trivial, trivial⟩

theorem a25938 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25938 ⟨trivial, a25937, trivial⟩

theorem a25939 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25939 ⟨trivial, a25938, trivial⟩

theorem a25940 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0648.g25940 ⟨trivial, trivial, trivial, trivial⟩

theorem a25941 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0648.g25941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25942 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 47 Block0648.g25942 ⟨a25941, trivial, a25940, trivial, trivial, trivial, trivial, trivial⟩

theorem a25943 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0648.g25943 ⟨a25942, a25939, trivial, a25936, trivial, trivial⟩

theorem a25944 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0648.g25944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25945 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0648.g25945 ⟨a25944, trivial, trivial, trivial⟩

theorem a25946 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0648.g25946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25947 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0648.g25947 ⟨a25946, trivial, trivial, trivial, trivial⟩

theorem a25948 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25948 ⟨trivial, a25947, trivial⟩

theorem a25949 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0648.g25949 ⟨trivial, a25948, a25945, trivial⟩

theorem a25950 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0648.g25950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25951 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0648.g25951 ⟨a25950, trivial, trivial, trivial, trivial, trivial⟩

theorem a25952 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0648.g25952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25953 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25953 ⟨trivial, a25952, trivial⟩

theorem a25954 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0648.g25954 ⟨trivial, a25953, trivial, trivial⟩

theorem a25955 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0648.g25955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25956 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0648.g25956 ⟨trivial, a25955, trivial⟩

theorem a25957 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0648.g25957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25958 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0648.g25958 ⟨a25957, a25956, a25954, trivial, trivial, trivial, a25951, trivial⟩

theorem a25959 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0648.g25959 ⟨a25958, a25949, a25943, trivial⟩

theorem a25960 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0649.g25960 ⟨trivial, trivial, trivial, trivial⟩

theorem a25961 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25961 ⟨trivial, a25960, trivial⟩

theorem a25962 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0649.g25962 ⟨a25961, a25959, trivial⟩

theorem a25963 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0649.g25963 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25964 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0649.g25964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25965 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0649.g25965 ⟨a25964, trivial, a25963, trivial⟩

theorem a25966 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0649.g25966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25967 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0649.g25967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25968 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25968 ⟨trivial, a25967, trivial⟩

theorem a25969 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0649.g25969 ⟨trivial, a25968, trivial, a25966, trivial⟩

theorem a25970 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25970 ⟨trivial, a25969, trivial⟩

theorem a25971 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0649.g25971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25972 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0649.g25972 ⟨a25971, a25970, trivial, trivial, trivial, trivial, trivial, a25965, trivial⟩

theorem a25973 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0649.g25973 ⟨a25972, a25962, a25935, a25931, trivial, trivial⟩

theorem a25974 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0649.g25974 ⟨trivial, trivial, trivial, trivial⟩

theorem a25975 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25975 ⟨trivial, a25974, trivial⟩

theorem a25976 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0649.g25976 ⟨trivial, a25975, trivial, trivial, trivial, trivial⟩

theorem a25977 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0649.g25977 ⟨a25976, trivial⟩

theorem a25978 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0649.g25978 ⟨a25977, a25973, trivial⟩

theorem a25979 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0649.g25979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25980 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0649.g25980 ⟨trivial, trivial, trivial, a25979, trivial, trivial⟩

theorem a25981 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0649.g25981 ⟨trivial, trivial, a25980, trivial⟩

theorem a25982 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25982 ⟨trivial, a25981, trivial⟩

theorem a25983 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0649.g25983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25984 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0649.g25984 ⟨a25983, a25982, trivial, trivial, trivial, trivial⟩

theorem a25985 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0649.g25985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25986 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0649.g25986 ⟨trivial, trivial, trivial, trivial⟩

theorem a25987 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0649.g25987 ⟨trivial, trivial, a25986, trivial⟩

theorem a25988 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0649.g25988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25989 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0649.g25989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25990 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25990 ⟨trivial, a25989, trivial⟩

theorem a25991 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0649.g25991 ⟨trivial, a25990, trivial, trivial⟩

theorem a25992 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0649.g25992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25993 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0649.g25993 ⟨a25992, a25991, trivial, a25988, trivial⟩

theorem a25994 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0649.g25994 ⟨trivial, a25993, trivial⟩

theorem a25995 : GoodAt (mkPar 11 4) tab11 [5, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0649.g25995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25996 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0649.g25996 ⟨a25995, a25994, a25987, a25985, trivial, trivial, trivial⟩

theorem a25997 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0649.g25997 ⟨a25996, trivial⟩

theorem a25998 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0649.g25998 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25999 : GoodAt (mkPar 11 4) tab11 [4, 4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0649.g25999 ⟨a25998, trivial⟩

theorem a26000 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0650.g26000 ⟨a25999, a25997, trivial, trivial, a25984, trivial⟩

theorem a26001 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0650.g26001 ⟨a26000, a25978, trivial, trivial, a25930, trivial⟩

theorem a26002 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0650.g26002 ⟨a26001, a25899, a25755, trivial, a25746, trivial⟩

theorem a26003 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0650.g26003 ⟨a26002, a25662, trivial, trivial⟩

theorem a26004 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0650.g26004 ⟨a26003, a25382, trivial⟩

theorem a26005 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0650.g26005 ⟨trivial, trivial, trivial⟩

theorem a26006 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26007 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26007 ⟨a26006, trivial, trivial⟩

theorem a26008 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0650.g26008 ⟨a26007, a26005, trivial⟩

theorem a26009 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26010 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26010 ⟨a26009, trivial, trivial⟩

theorem a26011 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0650.g26011 ⟨trivial, a26010, trivial⟩

theorem a26012 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0650.g26012 ⟨trivial, trivial, trivial, trivial⟩

theorem a26013 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0650.g26013 ⟨trivial, trivial, trivial, trivial⟩

theorem a26014 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0650.g26014 ⟨trivial, a26013, trivial⟩

theorem a26015 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0650.g26015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26016 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0650.g26016 ⟨a26015, a26014, trivial, trivial, a26012, trivial⟩

theorem a26017 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0650.g26017 ⟨a26016, a26011, trivial, trivial⟩

theorem a26018 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0650.g26018 ⟨a26017, a26008, trivial⟩

theorem a26019 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26020 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26020 ⟨a26019, trivial, trivial⟩

theorem a26021 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26021 ⟨a26020, trivial, trivial⟩

theorem a26022 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26023 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26023 ⟨a26022, trivial, trivial⟩

theorem a26024 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26025 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26025 ⟨a26024, trivial, trivial⟩

theorem a26026 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0650.g26026 ⟨trivial, a26025, trivial⟩

theorem a26027 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0650.g26027 ⟨trivial, trivial, trivial, trivial⟩

theorem a26028 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0650.g26028 ⟨trivial, trivial, trivial, trivial⟩

theorem a26029 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0650.g26029 ⟨trivial, a26028, trivial⟩

theorem a26030 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0650.g26030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26031 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0650.g26031 ⟨a26030, a26029, trivial, trivial, a26027, trivial⟩

theorem a26032 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0650.g26032 ⟨a26031, a26026, trivial, a26023, trivial⟩

theorem a26033 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0650.g26033 ⟨a26032, a26021, trivial⟩

theorem a26034 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0650.g26034 ⟨trivial, trivial, trivial⟩

theorem a26035 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0650.g26035 ⟨a26034, a26033, trivial⟩

theorem a26036 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0650.g26036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26037 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0650.g26037 ⟨a26036, trivial, trivial⟩

theorem a26038 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0650.g26038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26039 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0650.g26039 ⟨a26038, trivial, trivial, trivial⟩

theorem a26040 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0651.g26040 ⟨a26039, a26037, trivial⟩

theorem a26041 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0651.g26041 ⟨trivial, trivial, trivial⟩

theorem a26042 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26042 ⟨trivial, a26041, trivial⟩

theorem a26043 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0651.g26043 ⟨trivial, trivial, trivial, trivial⟩

theorem a26044 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26044 ⟨trivial, a26043, trivial⟩

theorem a26045 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0651.g26045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26046 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0651.g26046 ⟨a26045, a26044, trivial, trivial, a26042, trivial⟩

theorem a26047 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0651.g26047 ⟨a26046, a26040, trivial⟩

theorem a26048 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0651.g26048 ⟨trivial, trivial, trivial, trivial⟩

theorem a26049 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0651.g26049 ⟨a26048, trivial, trivial⟩

theorem a26050 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0651.g26050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26051 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0651.g26051 ⟨a26050, trivial, trivial⟩

theorem a26052 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26052 ⟨trivial, a26051, trivial⟩

theorem a26053 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0651.g26053 ⟨trivial, trivial, trivial⟩

theorem a26054 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0651.g26054 ⟨trivial, trivial, trivial, trivial⟩

theorem a26055 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26055 ⟨trivial, a26054, trivial⟩

theorem a26056 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0651.g26056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26057 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0651.g26057 ⟨a26056, a26055, trivial, trivial, a26053, trivial⟩

theorem a26058 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0651.g26058 ⟨a26057, a26052, a26049, trivial⟩

theorem a26059 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26059 ⟨trivial, a26058, trivial⟩

theorem a26060 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0651.g26060 ⟨trivial, trivial, trivial, trivial⟩

theorem a26061 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26061 ⟨trivial, a26060, trivial⟩

theorem a26062 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0651.g26062 ⟨trivial, trivial, trivial⟩

theorem a26063 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26063 ⟨trivial, a26062, trivial⟩

theorem a26064 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0651.g26064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26065 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0651.g26065 ⟨a26064, a26063, a26061, trivial⟩

theorem a26066 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0651.g26066 ⟨trivial, trivial, trivial⟩

theorem a26067 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0651.g26067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26068 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0651.g26068 ⟨a26067, a26066, trivial, trivial, trivial⟩

theorem a26069 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26069 ⟨trivial, a26068, trivial⟩

theorem a26070 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0651.g26070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26071 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0651.g26071 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26072 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26072 ⟨trivial, a26071, trivial⟩

theorem a26073 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0651.g26073 ⟨trivial, a26072, trivial, trivial, trivial, a26070, trivial⟩

theorem a26074 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0651.g26074 ⟨a26073, a26069, trivial, trivial, trivial, a26065, trivial⟩

theorem a26075 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0651.g26075 ⟨a26074, a26059, trivial, trivial, a26047, trivial⟩

theorem a26076 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0651.g26076 ⟨a26075, a26035, a26018, trivial⟩

theorem a26077 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0651.g26077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26078 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0651.g26078 ⟨a26077, trivial, trivial, trivial⟩

theorem a26079 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0651.g26079 ⟨trivial, a26078, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
