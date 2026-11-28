module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0024
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0025
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0026
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0027
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0005

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a960 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g960 ⟨a959, a952, trivial⟩

theorem a961 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g961 ⟨trivial, trivial, trivial, trivial⟩

theorem a962 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g962 ⟨trivial, trivial, trivial, trivial⟩

theorem a963 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0024.g963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a962, trivial⟩

theorem a964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0024.g964 ⟨a963, a961, trivial, trivial, trivial, trivial⟩

theorem a965 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a966 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0024.g966 ⟨a965, trivial, trivial, trivial, trivial, trivial⟩

theorem a967 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g967 ⟨trivial, a966, trivial⟩

theorem a968 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a969 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0024.g969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a968, trivial⟩

theorem a970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0024.g970 ⟨a969, a967, trivial, a964, trivial⟩

theorem a971 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0024.g971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a972 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g972 ⟨trivial, a971, trivial⟩

theorem a973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g973 ⟨trivial, a972, trivial, trivial, trivial, trivial⟩

theorem a974 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0024.g974 ⟨trivial, trivial, trivial, trivial, a973, trivial⟩

theorem a975 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g975 ⟨a974, a970, trivial⟩

theorem a976 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a977 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g977 ⟨trivial, a976, trivial⟩

theorem a978 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g978 ⟨trivial, a977, trivial, trivial, trivial, trivial⟩

theorem a979 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g979 ⟨trivial, trivial, trivial⟩

theorem a980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0024.g980 ⟨trivial, a979, trivial, trivial, trivial, trivial⟩

theorem a981 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g981 ⟨trivial, a980, trivial⟩

theorem a982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0024.g982 ⟨trivial, a981, a978, trivial⟩

theorem a983 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g983 ⟨trivial, trivial, trivial, trivial⟩

theorem a984 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g984 ⟨trivial, a983, trivial⟩

theorem a985 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0024.g985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a986 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0024.g986 ⟨a985, a984, trivial, trivial, trivial, a982, trivial⟩

theorem a987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0024.g987 ⟨a986, trivial, a975, trivial⟩

theorem a988 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0024.g988 ⟨trivial, trivial, trivial, trivial⟩

theorem a989 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0024.g989 ⟨trivial, trivial, trivial, a988, trivial⟩

theorem a990 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0024.g990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a991 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0024.g991 ⟨a990, a989, trivial⟩

theorem a992 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g992 ⟨trivial, trivial, trivial⟩

theorem a993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g993 ⟨trivial, trivial, trivial⟩

theorem a994 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g994 ⟨trivial, a993, trivial⟩

theorem a995 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g995 ⟨trivial, a994, trivial⟩

theorem a996 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0024.g996 ⟨trivial, trivial, trivial⟩

theorem a997 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0024.g997 ⟨trivial, a996, trivial⟩

theorem a998 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0024.g998 ⟨trivial, a997, a995, a992, trivial⟩

theorem a999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0024.g999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0025.g1000 ⟨trivial, trivial, trivial, a999, trivial⟩

theorem a1001 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1002 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1002 ⟨a1001, a1000, trivial⟩

theorem a1003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1003 ⟨trivial, trivial, trivial, trivial⟩

theorem a1004 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0025.g1004 ⟨trivial, trivial, trivial, trivial, a1003, trivial⟩

theorem a1005 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1005 ⟨a1004, a1002, trivial⟩

theorem a1006 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1006 ⟨trivial, a1005, trivial⟩

theorem a1007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1008 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0025.g1008 ⟨trivial, trivial, trivial, trivial, a1007, trivial⟩

theorem a1009 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1010 ⟨trivial, a1009, trivial⟩

theorem a1011 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0025.g1011 ⟨trivial, a1010, a1008, trivial⟩

theorem a1012 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1013 ⟨trivial, trivial, a1012, trivial⟩

theorem a1014 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1014 ⟨trivial, a1013, trivial⟩

theorem a1015 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1016 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0025.g1016 ⟨a1015, a1014, trivial, a1011, trivial⟩

theorem a1017 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0025.g1018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1019 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1019 ⟨trivial, trivial, a1018, trivial⟩

theorem a1020 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0025.g1020 ⟨trivial, trivial, a1019, trivial⟩

theorem a1021 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1021 ⟨trivial, a1020, trivial⟩

theorem a1022 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0025.g1022 ⟨trivial, trivial, trivial, trivial⟩

theorem a1023 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0025.g1023 ⟨trivial, trivial, trivial, a1022, trivial⟩

theorem a1024 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0025.g1024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1023, trivial⟩

theorem a1025 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0025.g1025 ⟨a1024, a1021, trivial, a1017, trivial, trivial, trivial, a1016, trivial⟩

theorem a1026 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0025.g1026 ⟨a1025, a1006, a998, a991, trivial, trivial, a987, trivial⟩

theorem a1027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0025.g1027 ⟨a1026, a960, trivial, trivial⟩

theorem a1028 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0025.g1028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1029 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0025.g1029 ⟨a1028, trivial, trivial, trivial⟩

theorem a1030 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1030 ⟨trivial, a1029, trivial⟩

theorem a1031 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0025.g1031 ⟨a1030, a1027, trivial⟩

theorem a1032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0025.g1032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1033 ⟨trivial, a1032, trivial⟩

theorem a1034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1034 ⟨trivial, a1033, trivial⟩

theorem a1035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1035 ⟨trivial, a1034, trivial⟩

theorem a1036 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0025.g1037 ⟨a1036, trivial, trivial, trivial, a1035, trivial⟩

theorem a1038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0025.g1038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0025.g1039 ⟨trivial, a1038, trivial⟩

theorem a1040 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1040 ⟨trivial, a1039, trivial⟩

theorem a1041 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1041 ⟨trivial, a1040, trivial⟩

theorem a1042 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0026.g1042 ⟨trivial, trivial, trivial, trivial, trivial, a1041, trivial⟩

theorem a1043 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0026.g1043 ⟨a1042, a1037, trivial⟩

theorem a1044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1046 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1046 ⟨trivial, a1045, trivial⟩

theorem a1047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0026.g1047 ⟨trivial, a1046, trivial, a1044, trivial⟩

theorem a1048 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1048 ⟨trivial, a1047, trivial⟩

theorem a1049 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0026.g1049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1050 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0026.g1050 ⟨a1049, trivial, a1048, trivial⟩

theorem a1051 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1052 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1052 ⟨trivial, a1051, trivial⟩

theorem a1053 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1054 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0026.g1054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0026.g1055 ⟨trivial, trivial, trivial, a1054, trivial⟩

theorem a1056 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1056 ⟨trivial, a1055, trivial⟩

theorem a1057 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1057 ⟨trivial, trivial, a1056, trivial⟩

theorem a1058 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1058 ⟨trivial, a1057, trivial⟩

theorem a1059 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0026.g1059 ⟨trivial, trivial, trivial⟩

theorem a1060 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1060 ⟨trivial, trivial, a1059, trivial⟩

theorem a1061 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0026.g1061 ⟨trivial, trivial, trivial, trivial⟩

theorem a1062 : GoodAt (mkPar 12 5) tab12 [8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0026.g1062 ⟨a1061, trivial⟩

theorem a1063 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0026.g1063 ⟨a1062, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1060, trivial⟩

theorem a1064 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 102 Block0026.g1064 ⟨a1063, a1058, trivial, trivial, a1053, a1052, trivial, trivial, a1050, trivial⟩

theorem a1065 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0026.g1065 ⟨a1064, trivial, a1043, trivial, trivial⟩

theorem a1066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0026.g1066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1067 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1067 ⟨trivial, a1066, trivial⟩

theorem a1068 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0026.g1068 ⟨trivial, a1067, trivial, trivial⟩

theorem a1069 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1069 ⟨trivial, a1068, trivial⟩

theorem a1070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0026.g1070 ⟨trivial, trivial, trivial⟩

theorem a1071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1071 ⟨trivial, a1070, trivial⟩

theorem a1072 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0026.g1072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1073 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0026.g1073 ⟨a1072, a1071, trivial, trivial, trivial⟩

theorem a1074 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0026.g1074 ⟨trivial, trivial, a1073, trivial⟩

theorem a1075 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0026.g1075 ⟨trivial, trivial, trivial⟩

theorem a1076 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1076 ⟨trivial, a1075, trivial⟩

theorem a1077 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0026.g1077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1078 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0026.g1078 ⟨a1077, a1076, trivial, trivial, trivial⟩

theorem a1079 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0026.g1079 ⟨trivial, a1078, trivial⟩

theorem a1080 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1081 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0027.g1081 ⟨a1080, a1079, a1074, trivial⟩

theorem a1082 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0027.g1082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1083 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0027.g1083 ⟨a1082, trivial, trivial, trivial⟩

theorem a1084 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0027.g1084 ⟨trivial, trivial, a1083, trivial⟩

theorem a1085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1086 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1087 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0027.g1087 ⟨a1086, trivial, a1085, trivial⟩

theorem a1088 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0027.g1089 ⟨a1088, trivial, trivial, trivial, trivial⟩

theorem a1090 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0027.g1091 ⟨a1090, trivial, trivial, a1089, trivial⟩

theorem a1092 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1093 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1093 ⟨a1092, a1091, trivial⟩

theorem a1094 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1094 ⟨trivial, trivial, trivial, trivial⟩

theorem a1095 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0027.g1095 ⟨trivial, trivial, trivial, trivial, a1094, trivial⟩

theorem a1096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1096 ⟨a1095, a1093, trivial⟩

theorem a1097 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1097 ⟨trivial, a1096, trivial⟩

theorem a1098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0027.g1099 ⟨trivial, trivial, trivial, trivial, a1098, trivial⟩

theorem a1100 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1100 ⟨trivial, a1099, trivial⟩

theorem a1101 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1102 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0027.g1102 ⟨a1101, trivial, a1100, trivial⟩

theorem a1103 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1103 ⟨trivial, trivial, trivial, trivial⟩

theorem a1104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1104 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1105 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0027.g1105 ⟨trivial, trivial, a1104, trivial⟩

theorem a1106 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0027.g1106 ⟨trivial, trivial, a1105, trivial⟩

theorem a1107 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1107 ⟨trivial, a1106, trivial⟩

theorem a1108 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0027.g1108 ⟨trivial, trivial, trivial, trivial⟩

theorem a1109 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0027.g1109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1108, trivial⟩

theorem a1110 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0027.g1110 ⟨a1109, a1107, trivial, trivial, a1103, trivial, trivial, a1102, trivial⟩

theorem a1111 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0027.g1111 ⟨a1110, a1097, a1087, trivial, trivial⟩

theorem a1112 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0027.g1112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1113 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1113 ⟨trivial, a1112, trivial⟩

theorem a1114 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0027.g1114 ⟨a1113, a1111, trivial⟩

theorem a1115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0027.g1115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1116 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0027.g1116 ⟨trivial, trivial, a1115, trivial⟩

theorem a1117 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0027.g1117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1118 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0027.g1118 ⟨trivial, trivial, trivial, a1117, trivial⟩

theorem a1119 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0027.g1119 ⟨trivial, a1118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
