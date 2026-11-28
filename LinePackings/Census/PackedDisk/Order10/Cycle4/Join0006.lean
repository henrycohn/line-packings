module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0024
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0025
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0026
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0027
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0004
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0005

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a960 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0024.g960 ⟨trivial, trivial, a959, trivial⟩

theorem a961 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g961 ⟨trivial, trivial, trivial, trivial⟩

theorem a962 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g962 ⟨trivial, trivial, trivial, trivial⟩

theorem a963 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0024.g963 ⟨trivial, trivial, a962, trivial, trivial⟩

theorem a964 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g964 ⟨trivial, trivial, trivial, trivial⟩

theorem a965 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a966 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0024.g966 ⟨trivial, trivial, a965, a964, trivial⟩

theorem a967 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a968 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a969 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g969 ⟨trivial, a968, trivial⟩

theorem a970 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0024.g970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a971 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0024.g971 ⟨a970, a969, trivial, a967, trivial, trivial, trivial, a966, trivial⟩

theorem a972 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0024.g972 ⟨a971, trivial, a963, a961, trivial, trivial⟩

theorem a973 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g973 ⟨trivial, a972, trivial⟩

theorem a974 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g974 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a975 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0024.g975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a976 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 27 Block0024.g976 ⟨a975, trivial, trivial, a974, trivial, trivial, trivial⟩

theorem a977 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g977 ⟨trivial, trivial, trivial, trivial⟩

theorem a978 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a979 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g979 ⟨trivial, a978, trivial⟩

theorem a980 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0024.g980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a981 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0024.g981 ⟨a980, a979, trivial, trivial, trivial, trivial, trivial⟩

theorem a982 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g982 ⟨trivial, a981, trivial⟩

theorem a983 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0024.g983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a984 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0024.g984 ⟨a983, a982, trivial, a977, trivial, trivial, trivial, a976, trivial⟩

theorem a985 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0024.g985 ⟨a984, a973, a960, a957, trivial, trivial⟩

theorem a986 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g986 ⟨trivial, trivial, trivial⟩

theorem a987 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g987 ⟨trivial, a986, trivial, trivial, trivial, trivial⟩

theorem a988 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g988 ⟨trivial, a987, trivial⟩

theorem a989 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g989 ⟨a988, a985, trivial⟩

theorem a990 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a991 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a992 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g992 ⟨trivial, trivial, trivial, trivial⟩

theorem a993 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a994 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0024.g994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a995 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 11 Block0024.g995 ⟨a994, trivial, a993, trivial, trivial, trivial⟩

theorem a996 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g996 ⟨trivial, a995, trivial⟩

theorem a997 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0024.g997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a998 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 1 Block0024.g998 ⟨a997, a996, a992, a991, a990, trivial, trivial⟩

theorem a999 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1000 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1000 ⟨trivial, trivial, a999, trivial⟩

theorem a1001 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1001 ⟨trivial, trivial, trivial, trivial⟩

theorem a1002 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0025.g1002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1003 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0025.g1003 ⟨a1002, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1004 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1004 ⟨trivial, a1003, trivial⟩

theorem a1005 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0025.g1005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1006 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 7 Block0025.g1006 ⟨a1005, a1004, a1001, trivial, trivial, trivial, trivial⟩

theorem a1007 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1007 ⟨trivial, a1006, trivial⟩

theorem a1008 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1009 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1010 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0025.g1010 ⟨a1009, trivial⟩

theorem a1011 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0025.g1011 ⟨a1010, trivial, trivial, trivial, trivial, a1008, trivial⟩

theorem a1012 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0025.g1012 ⟨a1011, a1007, a1000, trivial, trivial, trivial, a998, trivial⟩

theorem a1013 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0025.g1013 ⟨a1012, a989, a952, trivial, trivial, a945, trivial⟩

theorem a1014 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0025.g1014 ⟨a1013, a891, a743, trivial⟩

theorem a1015 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1016 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1016 ⟨trivial, trivial, a1015, trivial⟩

theorem a1017 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1018 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1018 ⟨trivial, a1017, trivial⟩

theorem a1019 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0025.g1019 ⟨trivial, a1018, a1016, trivial, trivial⟩

theorem a1020 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1020 ⟨trivial, trivial, trivial, trivial⟩

theorem a1021 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1022 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0025.g1022 ⟨a1021, a1020, trivial, trivial, trivial⟩

theorem a1023 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1023 ⟨trivial, trivial, trivial, trivial⟩

theorem a1024 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0025.g1024 ⟨a1023, trivial, a1022, trivial⟩

theorem a1025 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1026 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1026 ⟨trivial, trivial, trivial, trivial⟩

theorem a1027 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0025.g1027 ⟨trivial, trivial, a1026, trivial, trivial⟩

theorem a1028 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1029 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1030 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0025.g1030 ⟨a1029, trivial, trivial, trivial, trivial⟩

theorem a1031 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1031 ⟨trivial, a1030, trivial⟩

theorem a1032 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0025.g1032 ⟨trivial, a1031, a1028, trivial⟩

theorem a1033 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1033 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1034 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1035 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1035 ⟨trivial, trivial, trivial, trivial⟩

theorem a1036 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1037 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1037 ⟨trivial, a1036, trivial⟩

theorem a1038 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1039 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0025.g1039 ⟨a1038, a1037, a1035, a1034, trivial, trivial, trivial, a1033, trivial⟩

theorem a1040 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0026.g1040 ⟨a1039, a1032, a1027, a1025, trivial, trivial⟩

theorem a1041 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1042 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1042 ⟨trivial, a1041, trivial⟩

theorem a1043 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0026.g1043 ⟨a1042, a1040, trivial⟩

theorem a1044 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1044 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1045 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0026.g1045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1046 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 11 Block0026.g1046 ⟨a1045, trivial, a1044, trivial, trivial, trivial⟩

theorem a1047 : GoodAt (mkPar 10 4) tab10 [3, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1048 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1049 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1049 ⟨trivial, trivial, a1048, trivial⟩

theorem a1050 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1051 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1051 ⟨trivial, a1050, trivial⟩

theorem a1052 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0026.g1052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1053 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0026.g1053 ⟨a1052, a1051, trivial, trivial, trivial, trivial, trivial⟩

theorem a1054 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1054 ⟨trivial, a1053, trivial⟩

theorem a1055 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1056 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0026.g1056 ⟨a1055, a1054, a1049, a1047, trivial, trivial, a1046, trivial⟩

theorem a1057 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0026.g1057 ⟨a1056, a1043, a1024, a1019, trivial, trivial⟩

theorem a1058 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1059 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1059 ⟨trivial, a1058, trivial⟩

theorem a1060 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1060 ⟨trivial, a1059, trivial⟩

theorem a1061 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1062 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0026.g1062 ⟨a1061, trivial, trivial, trivial, trivial⟩

theorem a1063 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1063 ⟨a1062, trivial⟩

theorem a1064 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0026.g1064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1065 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0026.g1065 ⟨a1064, a1063, a1060, trivial, trivial⟩

theorem a1066 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1066 ⟨trivial, trivial, trivial, trivial⟩

theorem a1067 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0026.g1067 ⟨a1066, trivial, a1065, trivial⟩

theorem a1068 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1069 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1069 ⟨trivial, trivial, a1068, trivial⟩

theorem a1070 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1071 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1071 ⟨trivial, a1070, trivial⟩

theorem a1072 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0026.g1072 ⟨trivial, a1071, a1069, trivial⟩

theorem a1073 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1074 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0026.g1074 ⟨a1073, trivial, trivial, trivial, trivial, trivial⟩

theorem a1075 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1075 ⟨trivial, trivial, trivial, trivial⟩

theorem a1076 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1077 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1077 ⟨trivial, a1076, trivial⟩

theorem a1078 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1078 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1079 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0026.g1079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1078, trivial⟩

theorem a1080 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 3 Block0027.g1080 ⟨a1079, a1077, a1075, trivial, trivial, trivial⟩

theorem a1081 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1081 ⟨trivial, a1080, trivial⟩

theorem a1082 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1082 ⟨trivial, trivial, trivial, trivial⟩

theorem a1083 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0027.g1083 ⟨a1082, a1081, a1074, trivial⟩

theorem a1084 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1084 ⟨trivial, trivial, trivial, trivial⟩

theorem a1085 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1086 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1087 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1088 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1088 ⟨trivial, a1087, trivial⟩

theorem a1089 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0027.g1089 ⟨trivial, a1088, a1086, trivial⟩

theorem a1090 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1091 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1091 ⟨trivial, trivial, trivial, trivial⟩

theorem a1092 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1093 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 94 Block0027.g1093 ⟨a1092, trivial, a1091, trivial, trivial, trivial, trivial, a1090, trivial⟩

theorem a1094 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0027.g1094 ⟨a1093, a1089, a1085, a1084, trivial, trivial⟩

theorem a1095 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1095 ⟨trivial, a1094, trivial⟩

theorem a1096 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1097 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0027.g1097 ⟨a1096, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1098 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1098 ⟨trivial, trivial, trivial, trivial⟩

theorem a1099 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1100 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1101 : GoodAt (mkPar 10 4) tab10 [1, 5, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1101 ⟨trivial, a1100, trivial⟩

theorem a1102 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0027.g1102 ⟨trivial, a1101, a1099, trivial⟩

theorem a1103 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1104 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1104 ⟨trivial, a1103, trivial⟩

theorem a1105 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1106 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0027.g1106 ⟨a1105, a1104, a1102, a1098, trivial, trivial, trivial, a1097, trivial⟩

theorem a1107 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0027.g1107 ⟨a1106, a1095, a1083, a1072, trivial, trivial⟩

theorem a1108 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1109 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1109 ⟨trivial, a1108, trivial⟩

theorem a1110 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1110 ⟨a1109, a1107, trivial⟩

theorem a1111 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1111 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1112 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1113 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 29 Block0027.g1113 ⟨trivial, trivial, trivial, a1112, trivial, trivial⟩

theorem a1114 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1115 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1115 ⟨trivial, a1114, trivial⟩

theorem a1116 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0027.g1116 ⟨trivial, a1115, trivial, trivial, trivial⟩

theorem a1117 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0027.g1117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1118 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0027.g1118 ⟨a1117, trivial, trivial, trivial, trivial, trivial⟩

theorem a1119 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1119 ⟨trivial, a1118, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
