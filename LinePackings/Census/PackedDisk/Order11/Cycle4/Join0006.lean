module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0024
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0025
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0026
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0027
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0005

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a960 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0024.g960 ⟨a959, a957, trivial, a953, trivial, trivial, trivial, a952, trivial⟩

theorem a961 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 18 Block0024.g961 ⟨a960, a944, trivial, a926, a922, trivial, a920, trivial⟩

theorem a962 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0024.g962 ⟨a961, a891, a855, trivial, trivial⟩

theorem a963 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g963 ⟨trivial, trivial, trivial, trivial⟩

theorem a964 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g964 ⟨trivial, a963, trivial⟩

theorem a965 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g965 ⟨trivial, trivial, trivial, trivial⟩

theorem a966 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0024.g966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a965, trivial⟩

theorem a967 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0024.g967 ⟨a966, a964, trivial, trivial, trivial⟩

theorem a968 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g968 ⟨trivial, a967, trivial⟩

theorem a969 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g969 ⟨a968, a962, trivial⟩

theorem a970 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a971 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g971 ⟨trivial, a970, trivial⟩

theorem a972 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a973 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0024.g973 ⟨a972, a971, trivial, trivial, trivial, trivial⟩

theorem a974 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a975 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0024.g975 ⟨a974, trivial, a973, trivial⟩

theorem a976 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g976 ⟨trivial, trivial, trivial⟩

theorem a977 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a978 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0024.g978 ⟨a977, a976, a975, trivial⟩

theorem a979 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g979 ⟨trivial, a978, trivial⟩

theorem a980 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a981 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0024.g981 ⟨trivial, trivial, a980, trivial⟩

theorem a982 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a983 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0024.g983 ⟨trivial, a982, a981, trivial⟩

theorem a984 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g984 ⟨trivial, trivial, trivial, trivial⟩

theorem a985 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0024.g985 ⟨trivial, trivial, trivial, a984, trivial⟩

theorem a986 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g986 ⟨trivial, a985, trivial⟩

theorem a987 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0024.g987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a988 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0024.g988 ⟨a987, a986, trivial, trivial, trivial, trivial, trivial, a983, trivial⟩

theorem a989 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0024.g989 ⟨a988, a979, trivial, trivial, trivial⟩

theorem a990 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g990 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a991 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0024.g991 ⟨trivial, trivial, a990, trivial⟩

theorem a992 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g992 ⟨trivial, trivial, trivial⟩

theorem a993 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a994 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0024.g994 ⟨a993, a992, trivial, trivial, trivial⟩

theorem a995 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g995 ⟨trivial, a994, trivial⟩

theorem a996 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0024.g996 ⟨trivial, a995, a991, trivial⟩

theorem a997 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g997 ⟨trivial, trivial, trivial⟩

theorem a998 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g998 ⟨trivial, a997, trivial⟩

theorem a999 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g999 ⟨trivial, a998, trivial⟩

theorem a1000 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1001 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0025.g1001 ⟨a1000, a999, trivial, trivial, trivial⟩

theorem a1002 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1002 ⟨trivial, trivial, trivial, trivial⟩

theorem a1003 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0025.g1003 ⟨a1002, trivial, a1001, trivial⟩

theorem a1004 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1005 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1005 ⟨trivial, trivial, trivial, trivial⟩

theorem a1006 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1006 ⟨trivial, trivial, a1005, trivial⟩

theorem a1007 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1008 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0025.g1008 ⟨a1007, trivial, trivial, trivial, trivial, trivial⟩

theorem a1009 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1010 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0025.g1010 ⟨a1009, trivial, trivial, a1008, trivial⟩

theorem a1011 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1011 ⟨trivial, trivial, trivial, trivial⟩

theorem a1012 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1013 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0025.g1013 ⟨trivial, trivial, trivial, a1012, trivial⟩

theorem a1014 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0025.g1014 ⟨trivial, trivial, trivial⟩

theorem a1015 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1016 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0025.g1016 ⟨a1015, a1014, trivial, trivial, trivial, trivial, a1013, trivial⟩

theorem a1017 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0025.g1017 ⟨a1016, a1011, a1010, trivial⟩

theorem a1018 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1018 ⟨trivial, a1017, trivial⟩

theorem a1019 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1020 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1021 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1022 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0025.g1022 ⟨a1021, a1020, a1019, trivial⟩

theorem a1023 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1024 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1024 ⟨trivial, a1023, trivial⟩

theorem a1025 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0025.g1025 ⟨trivial, a1024, trivial, trivial, trivial⟩

theorem a1026 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1026 ⟨trivial, a1025, trivial⟩

theorem a1027 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0025.g1027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1028 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0025.g1028 ⟨a1027, a1026, trivial, trivial, trivial, trivial, trivial, a1022, trivial⟩

theorem a1029 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0025.g1029 ⟨a1028, a1018, a1006, a1004, trivial, trivial⟩

theorem a1030 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1031 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1031 ⟨trivial, a1030, trivial⟩

theorem a1032 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1032 ⟨a1031, a1029, trivial⟩

theorem a1033 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1034 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0025.g1034 ⟨trivial, trivial, trivial, a1033, trivial⟩

theorem a1035 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1035 ⟨trivial, trivial, a1034, trivial⟩

theorem a1036 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1036 ⟨trivial, a1035, trivial⟩

theorem a1037 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0025.g1037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1038 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0025.g1038 ⟨a1037, a1036, trivial, trivial, trivial, trivial⟩

theorem a1039 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1039 ⟨trivial, trivial, trivial, trivial⟩

theorem a1040 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1041 : GoodAt (mkPar 11 4) tab11 [3, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1041 ⟨trivial, trivial, a1040, trivial⟩

theorem a1042 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1043 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0026.g1043 ⟨trivial, trivial, trivial, a1042, trivial⟩

theorem a1044 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1044 ⟨trivial, a1043, trivial⟩

theorem a1045 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0026.g1045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1046 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0026.g1046 ⟨a1045, a1044, trivial, trivial, trivial, trivial, trivial⟩

theorem a1047 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1047 ⟨trivial, a1046, trivial⟩

theorem a1048 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1049 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0026.g1049 ⟨a1048, a1047, a1041, a1039, trivial, a1038, trivial⟩

theorem a1050 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0026.g1050 ⟨a1049, a1032, a1003, a996, trivial, a989, trivial⟩

theorem a1051 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0026.g1051 ⟨a1050, a969, a849, a819, trivial, trivial⟩

theorem a1052 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0026.g1052 ⟨a1051, a805, trivial, trivial⟩

theorem a1053 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1053 ⟨trivial, trivial, trivial, trivial⟩

theorem a1054 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1054 ⟨trivial, a1053, trivial⟩

theorem a1055 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1055 ⟨trivial, trivial, trivial, trivial⟩

theorem a1056 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1056 ⟨trivial, a1055, trivial⟩

theorem a1057 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1057 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1058 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0026.g1058 ⟨trivial, trivial, trivial, trivial, trivial, a1057, trivial⟩

theorem a1059 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0026.g1059 ⟨a1058, a1056, trivial, trivial⟩

theorem a1060 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1060 ⟨a1059, trivial⟩

theorem a1061 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1062 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1062 ⟨a1061, trivial⟩

theorem a1063 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0026.g1063 ⟨trivial, trivial, trivial, trivial, trivial, a1062, trivial⟩

theorem a1064 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0026.g1064 ⟨a1063, a1060, trivial⟩

theorem a1065 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0026.g1065 ⟨trivial, trivial, trivial⟩

theorem a1066 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1066 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1067 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0026.g1067 ⟨a1066, trivial, trivial, trivial⟩

theorem a1068 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1068 ⟨a1067, trivial⟩

theorem a1069 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1070 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1070 ⟨a1069, trivial⟩

theorem a1071 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0026.g1071 ⟨trivial, trivial, trivial, trivial, trivial, a1070, trivial⟩

theorem a1072 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0026.g1072 ⟨a1071, trivial, a1068, trivial⟩

theorem a1073 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1073 ⟨trivial, a1072, trivial⟩

theorem a1074 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1075 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1075 ⟨a1074, trivial⟩

theorem a1076 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1076 ⟨trivial, trivial, a1075, trivial⟩

theorem a1077 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1078 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1078 ⟨trivial, a1077, trivial⟩

theorem a1079 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0026.g1079 ⟨trivial, a1078, trivial, trivial, trivial, trivial, a1076, trivial⟩

theorem a1080 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0027.g1080 ⟨a1079, a1073, trivial, a1065, trivial, trivial, a1064, trivial⟩

theorem a1081 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0027.g1081 ⟨a1080, a1054, trivial, trivial⟩

theorem a1082 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1082 ⟨trivial, trivial, trivial⟩

theorem a1083 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1083 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1084 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0027.g1084 ⟨a1083, trivial, trivial, trivial⟩

theorem a1085 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1085 ⟨trivial, a1084, trivial⟩

theorem a1086 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1087 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0027.g1087 ⟨a1086, trivial, trivial, trivial, trivial⟩

theorem a1088 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1089 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1089 ⟨a1088, a1087, trivial⟩

theorem a1090 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1090 ⟨trivial, trivial, trivial, trivial⟩

theorem a1091 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1091 ⟨trivial, a1090, trivial⟩

theorem a1092 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1092 ⟨trivial, trivial, trivial, trivial⟩

theorem a1093 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0027.g1093 ⟨trivial, trivial, trivial, trivial, trivial, a1092, trivial⟩

theorem a1094 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0027.g1094 ⟨a1093, a1091, trivial, trivial, trivial, a1089, trivial⟩

theorem a1095 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1095 ⟨a1094, a1085, trivial⟩

theorem a1096 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1096 ⟨trivial, a1095, trivial⟩

theorem a1097 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1098 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0027.g1098 ⟨a1097, trivial, trivial, trivial, trivial⟩

theorem a1099 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1099 ⟨trivial, a1098, trivial⟩

theorem a1100 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1100 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1101 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1101 ⟨trivial, a1100, trivial⟩

theorem a1102 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0027.g1102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1101, trivial⟩

theorem a1103 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1103 ⟨a1102, a1099, trivial⟩

theorem a1104 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1104 ⟨trivial, trivial, trivial⟩

theorem a1105 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1105 ⟨trivial, trivial, trivial⟩

theorem a1106 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1106 ⟨trivial, a1105, trivial⟩

theorem a1107 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1108 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0027.g1108 ⟨a1107, a1106, a1104, trivial⟩

theorem a1109 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1109 ⟨trivial, a1108, trivial⟩

theorem a1110 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1110 ⟨trivial, trivial, trivial, trivial⟩

theorem a1111 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1112 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1112 ⟨trivial, a1111, trivial⟩

theorem a1113 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0027.g1113 ⟨trivial, a1112, trivial, trivial, trivial, trivial, a1110, trivial⟩

theorem a1114 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0027.g1114 ⟨a1113, a1109, trivial, trivial, trivial, a1103, trivial⟩

theorem a1115 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0027.g1115 ⟨a1114, a1096, trivial, trivial, trivial⟩

theorem a1116 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1117 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1117 ⟨trivial, a1116, trivial⟩

theorem a1118 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1118 ⟨a1117, a1115, trivial⟩

theorem a1119 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1119 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
