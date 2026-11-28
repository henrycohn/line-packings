module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0024
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0025
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0026
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0027
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0005

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a960 : GoodAt (mkPar 11 5) tab11 [0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g960 ⟨trivial, a959, trivial⟩

theorem a961 : GoodAt (mkPar 11 5) tab11 [5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g961 ⟨trivial, a960, trivial⟩

theorem a962 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0024.g962 ⟨trivial, trivial, a961, trivial, trivial, trivial, trivial, a958, trivial⟩

theorem a963 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0024.g963 ⟨a962, a957, a954, trivial, trivial, trivial, a950, trivial⟩

theorem a964 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0024.g964 ⟨a963, a946, trivial, trivial, a941, trivial⟩

theorem a965 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g965 ⟨a964, a936, trivial⟩

theorem a966 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g966 ⟨trivial, trivial, trivial⟩

theorem a967 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g967 ⟨trivial, a966, trivial⟩

theorem a968 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g968 ⟨a967, a965, trivial⟩

theorem a969 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a970 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0024.g970 ⟨a969, trivial, trivial⟩

theorem a971 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0024.g971 ⟨a970, trivial, trivial⟩

theorem a972 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g972 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a973 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g973 ⟨a972, a971, trivial⟩

theorem a974 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0024.g974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a975 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0024.g975 ⟨a974, trivial, trivial, trivial, trivial⟩

theorem a976 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0024.g976 ⟨a975, trivial, trivial⟩

theorem a977 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a978 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g978 ⟨a977, a976, trivial⟩

theorem a979 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g979 ⟨trivial, a978, trivial⟩

theorem a980 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g980 ⟨trivial, trivial, trivial, trivial⟩

theorem a981 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g981 ⟨trivial, trivial, trivial, trivial⟩

theorem a982 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g982 ⟨trivial, a981, trivial⟩

theorem a983 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0024.g983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a984 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0024.g984 ⟨a983, a982, trivial, trivial, trivial, trivial, a980, trivial⟩

theorem a985 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0024.g985 ⟨a984, a979, a973, trivial⟩

theorem a986 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g986 ⟨trivial, trivial, trivial⟩

theorem a987 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g987 ⟨trivial, a986, trivial, trivial, trivial, trivial⟩

theorem a988 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0024.g988 ⟨a987, trivial, trivial⟩

theorem a989 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0024.g989 ⟨trivial, trivial, a988, trivial⟩

theorem a990 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g990 ⟨trivial, trivial, trivial⟩

theorem a991 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g991 ⟨trivial, a990, trivial⟩

theorem a992 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a993 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0024.g993 ⟨a992, a991, trivial, trivial⟩

theorem a994 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0024.g994 ⟨a993, trivial, trivial⟩

theorem a995 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g995 ⟨trivial, trivial, trivial⟩

theorem a996 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0024.g996 ⟨trivial, a995, trivial, trivial⟩

theorem a997 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g997 ⟨trivial, a996, trivial⟩

theorem a998 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g998 ⟨trivial, a997, trivial, trivial, trivial, trivial⟩

theorem a999 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g999 ⟨a998, a994, trivial⟩

theorem a1000 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1001 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0025.g1001 ⟨a1000, trivial, trivial, trivial, trivial, trivial⟩

theorem a1002 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0025.g1002 ⟨a1001, trivial, trivial⟩

theorem a1003 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1003 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1004 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1004 ⟨a1003, a1002, trivial⟩

theorem a1005 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1005 ⟨trivial, a1004, trivial⟩

theorem a1006 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1006 ⟨trivial, trivial, trivial, trivial⟩

theorem a1007 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0025.g1007 ⟨trivial, trivial, trivial⟩

theorem a1008 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1008 ⟨trivial, a1007, trivial⟩

theorem a1009 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0025.g1009 ⟨trivial, a1008, trivial, trivial⟩

theorem a1010 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1010 ⟨trivial, trivial, trivial, trivial⟩

theorem a1011 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1011 ⟨trivial, a1010, trivial⟩

theorem a1012 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1013 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0025.g1013 ⟨a1012, a1011, a1009, trivial⟩

theorem a1014 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1014 ⟨trivial, a1013, trivial⟩

theorem a1015 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1016 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1016 ⟨trivial, a1015, trivial⟩

theorem a1017 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0025.g1017 ⟨trivial, a1016, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1018 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0025.g1018 ⟨a1017, a1014, trivial, trivial, trivial, a1006, trivial⟩

theorem a1019 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0025.g1019 ⟨a1018, a1005, a999, trivial⟩

theorem a1020 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1020 ⟨trivial, trivial, trivial, trivial⟩

theorem a1021 : GoodAt (mkPar 11 5) tab11 [1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1021 ⟨trivial, a1020, trivial⟩

theorem a1022 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1022 ⟨a1021, a1019, trivial⟩

theorem a1023 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1023 ⟨trivial, trivial, trivial, trivial⟩

theorem a1024 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1024 ⟨trivial, trivial, trivial, trivial⟩

theorem a1025 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1025 ⟨trivial, a1024, trivial⟩

theorem a1026 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0025.g1026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1027 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0025.g1027 ⟨a1026, a1025, trivial, a1023, trivial⟩

theorem a1028 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1028 ⟨trivial, trivial, trivial, trivial⟩

theorem a1029 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1029 ⟨trivial, trivial, a1028, trivial⟩

theorem a1030 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1030 ⟨trivial, trivial, trivial, trivial⟩

theorem a1031 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1031 ⟨trivial, trivial, trivial, trivial⟩

theorem a1032 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1032 ⟨trivial, a1031, trivial⟩

theorem a1033 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0025.g1033 ⟨trivial, trivial, trivial⟩

theorem a1034 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0025.g1034 ⟨trivial, a1033, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1035 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0025.g1035 ⟨a1034, a1032, trivial, a1030, trivial⟩

theorem a1036 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1036 ⟨trivial, a1035, trivial⟩

theorem a1037 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1037 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1038 : GoodAt (mkPar 11 5) tab11 [3, 0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1038 ⟨trivial, a1037, trivial⟩

theorem a1039 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0025.g1039 ⟨trivial, a1038, trivial, trivial, trivial, trivial⟩

theorem a1040 : GoodAt (mkPar 11 5) tab11 [7, 7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1040 ⟨trivial, a1039, trivial⟩

theorem a1041 : GoodAt (mkPar 11 5) tab11 [7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0026.g1041 ⟨trivial, a1040, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1042 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0026.g1042 ⟨a1041, a1036, a1029, trivial, trivial, trivial, trivial, a1027, trivial⟩

theorem a1043 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0026.g1043 ⟨a1042, a1022, a989, trivial, trivial, a985, trivial⟩

theorem a1044 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0026.g1044 ⟨a1043, a968, a916, trivial⟩

theorem a1045 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1045 ⟨trivial, trivial, trivial, trivial⟩

theorem a1046 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1046 ⟨trivial, trivial, trivial, trivial⟩

theorem a1047 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1047 ⟨trivial, a1046, trivial⟩

theorem a1048 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1048 ⟨trivial, a1047, trivial⟩

theorem a1049 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1049 ⟨trivial, trivial, trivial, trivial⟩

theorem a1050 : GoodAt (mkPar 11 5) tab11 [6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1050 ⟨trivial, a1049, trivial⟩

theorem a1051 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0026.g1051 ⟨trivial, a1050, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1052 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0026.g1052 ⟨a1051, a1048, trivial, trivial, trivial, a1045, trivial⟩

theorem a1053 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1053 ⟨a1052, trivial, trivial⟩

theorem a1054 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1054 ⟨trivial, a1053, trivial⟩

theorem a1055 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0026.g1055 ⟨trivial, trivial, trivial⟩

theorem a1056 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1057 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1057 ⟨a1056, trivial, trivial⟩

theorem a1058 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1058 ⟨trivial, a1057, trivial⟩

theorem a1059 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1059 ⟨trivial, a1058, trivial⟩

theorem a1060 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0026.g1060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1061 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0026.g1061 ⟨a1060, a1059, trivial, trivial⟩

theorem a1062 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1062 ⟨trivial, a1061, trivial⟩

theorem a1063 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1064 : GoodAt (mkPar 11 5) tab11 [3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1064 ⟨a1063, trivial⟩

theorem a1065 : GoodAt (mkPar 11 5) tab11 [4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0026.g1065 ⟨trivial, a1064, trivial, trivial, trivial, trivial⟩

theorem a1066 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0026.g1066 ⟨a1065, a1062, trivial, trivial, a1055, trivial⟩

theorem a1067 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0026.g1067 ⟨a1066, a1054, trivial, trivial⟩

theorem a1068 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1068 ⟨a1067, trivial, trivial⟩

theorem a1069 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1070 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1070 ⟨a1069, trivial, trivial⟩

theorem a1071 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1072 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1072 ⟨trivial, a1071, trivial⟩

theorem a1073 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0026.g1073 ⟨trivial, a1072, trivial, trivial, trivial, trivial⟩

theorem a1074 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0026.g1074 ⟨a1073, trivial, trivial, a1070, trivial⟩

theorem a1075 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0026.g1075 ⟨a1074, a1068, trivial⟩

theorem a1076 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1077 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1077 ⟨a1076, trivial, trivial⟩

theorem a1078 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1079 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0026.g1079 ⟨a1078, trivial, trivial⟩

theorem a1080 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1080 ⟨trivial, a1079, trivial⟩

theorem a1081 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0027.g1081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1082 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0027.g1082 ⟨a1081, a1080, trivial, trivial, trivial, a1077, trivial⟩

theorem a1083 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0027.g1083 ⟨a1082, trivial, trivial⟩

theorem a1084 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1084 ⟨trivial, trivial, trivial⟩

theorem a1085 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1086 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0027.g1086 ⟨a1085, a1084, a1083, trivial⟩

theorem a1087 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1087 ⟨trivial, trivial, trivial⟩

theorem a1088 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0027.g1088 ⟨trivial, trivial, a1087, trivial⟩

theorem a1089 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1089 ⟨trivial, trivial, trivial⟩

theorem a1090 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1090 ⟨trivial, a1089, trivial⟩

theorem a1091 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0027.g1091 ⟨trivial, trivial, trivial⟩

theorem a1092 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1092 ⟨trivial, a1091, trivial⟩

theorem a1093 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0027.g1093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1094 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0027.g1094 ⟨a1093, a1092, a1090, trivial, trivial, a1088, trivial⟩

theorem a1095 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0027.g1095 ⟨a1094, trivial, trivial⟩

theorem a1096 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1096 ⟨trivial, a1095, trivial⟩

theorem a1097 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1098 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0027.g1098 ⟨a1097, trivial, trivial⟩

theorem a1099 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1100 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0027.g1100 ⟨a1099, trivial, trivial, trivial⟩

theorem a1101 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1101 ⟨trivial, a1100, trivial⟩

theorem a1102 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0027.g1102 ⟨trivial, a1101, trivial, trivial, trivial, a1098, trivial⟩

theorem a1103 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0027.g1103 ⟨a1102, a1096, trivial, trivial⟩

theorem a1104 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1105 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1106 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1106 ⟨trivial, a1105, trivial⟩

theorem a1107 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0027.g1107 ⟨trivial, a1106, trivial, trivial, a1104, trivial⟩

theorem a1108 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1108 ⟨a1107, a1103, trivial⟩

theorem a1109 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1109 ⟨trivial, a1108, trivial⟩

theorem a1110 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1111 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0027.g1111 ⟨a1110, trivial, trivial⟩

theorem a1112 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1112 ⟨trivial, a1111, trivial⟩

theorem a1113 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0027.g1113 ⟨trivial, a1112, trivial, trivial⟩

theorem a1114 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0027.g1114 ⟨trivial, trivial, trivial, a1113, trivial⟩

theorem a1115 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1116 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0027.g1116 ⟨a1115, trivial, trivial⟩

theorem a1117 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1117 ⟨trivial, a1116, trivial⟩

theorem a1118 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0027.g1118 ⟨trivial, a1117, trivial, trivial, trivial⟩

theorem a1119 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1119 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
