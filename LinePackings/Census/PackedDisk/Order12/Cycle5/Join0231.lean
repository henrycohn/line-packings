module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0924
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0925
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0926
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0927
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0230

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36960 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0924.g36960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0924.g36961 ⟨a36960, a36959, trivial⟩

theorem a36962 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36962 ⟨trivial, a36961, trivial⟩

theorem a36963 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0924.g36963 ⟨trivial, trivial, trivial, trivial⟩

theorem a36964 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36964 ⟨trivial, a36963, trivial⟩

theorem a36965 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0924.g36965 ⟨trivial, a36964, trivial, trivial, trivial, trivial, trivial⟩

theorem a36966 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0924.g36966 ⟨a36965, a36962, trivial, trivial⟩

theorem a36967 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36967 ⟨trivial, a36966, trivial⟩

theorem a36968 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0924.g36968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36969 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0924.g36969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36970 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0924.g36970 ⟨a36969, trivial⟩

theorem a36971 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0924.g36971 ⟨trivial, a36970, trivial, trivial⟩

theorem a36972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0924.g36972 ⟨trivial, trivial, trivial, trivial⟩

theorem a36973 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36973 ⟨trivial, a36972, trivial⟩

theorem a36974 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0924.g36974 ⟨trivial, a36973, trivial, trivial, trivial⟩

theorem a36975 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36975 ⟨trivial, a36974, trivial⟩

theorem a36976 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block0924.g36976 ⟨trivial, a36975, trivial, a36971, trivial, trivial, trivial, a36968, trivial⟩

theorem a36977 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0924.g36977 ⟨a36976, a36967, trivial, a36957, trivial, trivial, a36952, trivial⟩

theorem a36978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0924.g36978 ⟨a36977, a36945, trivial, trivial, a36933, trivial⟩

theorem a36979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0924.g36979 ⟨a36978, a36921, trivial⟩

theorem a36980 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0924.g36980 ⟨trivial, trivial, trivial⟩

theorem a36981 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36981 ⟨trivial, a36980, trivial⟩

theorem a36982 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0924.g36982 ⟨trivial, trivial, trivial, trivial⟩

theorem a36983 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0924.g36983 ⟨trivial, trivial, a36982, trivial⟩

theorem a36984 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36984 ⟨trivial, a36983, trivial⟩

theorem a36985 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0924.g36985 ⟨trivial, a36984, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36986 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0924.g36986 ⟨a36985, a36981, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0924.g36987 ⟨a36986, trivial, trivial, trivial, trivial⟩

theorem a36988 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0924.g36988 ⟨a36987, trivial, trivial⟩

theorem a36989 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0924.g36989 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0924.g36990 ⟨a36989, trivial, trivial, trivial⟩

theorem a36991 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0924.g36991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36992 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0924.g36992 ⟨a36991, trivial, trivial⟩

theorem a36993 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36993 ⟨trivial, a36992, trivial⟩

theorem a36994 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0924.g36994 ⟨trivial, trivial, trivial, trivial⟩

theorem a36995 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0924.g36995 ⟨trivial, a36994, trivial⟩

theorem a36996 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0924.g36996 ⟨trivial, a36995, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0924.g36997 ⟨a36996, a36993, trivial, trivial, a36990, trivial⟩

theorem a36998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0924.g36998 ⟨a36997, a36988, trivial⟩

theorem a36999 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0924.g36999 ⟨trivial, trivial, trivial⟩

theorem a37000 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37000 ⟨trivial, a36999, trivial⟩

theorem a37001 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0925.g37001 ⟨a37000, a36998, trivial⟩

theorem a37002 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37002 ⟨trivial, trivial, trivial⟩

theorem a37003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37003 ⟨trivial, trivial, trivial⟩

theorem a37004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37004 ⟨trivial, a37003, trivial⟩

theorem a37005 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37005 ⟨trivial, a37004, trivial⟩

theorem a37006 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37006 ⟨trivial, a37005, trivial⟩

theorem a37007 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37007 ⟨trivial, a37006, trivial⟩

theorem a37008 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0925.g37008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37009 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0925.g37009 ⟨a37008, a37007, trivial, trivial, a37002, trivial⟩

theorem a37010 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0925.g37010 ⟨a37009, trivial, trivial⟩

theorem a37011 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37011 ⟨trivial, trivial, trivial⟩

theorem a37012 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0925.g37012 ⟨trivial, trivial, a37011, trivial⟩

theorem a37013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37013 ⟨trivial, trivial, trivial⟩

theorem a37014 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37014 ⟨trivial, a37013, trivial⟩

theorem a37015 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37015 ⟨trivial, a37014, trivial⟩

theorem a37016 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37016 ⟨trivial, a37015, trivial⟩

theorem a37017 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0925.g37017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37018 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0925.g37018 ⟨a37017, a37016, trivial, trivial, a37012, trivial⟩

theorem a37019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0925.g37019 ⟨a37018, trivial, trivial⟩

theorem a37020 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37020 ⟨trivial, a37019, trivial⟩

theorem a37021 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37021 ⟨trivial, trivial, trivial⟩

theorem a37022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0925.g37022 ⟨trivial, a37021, trivial, trivial⟩

theorem a37023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37023 ⟨trivial, trivial, trivial⟩

theorem a37024 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37024 ⟨trivial, a37023, trivial⟩

theorem a37025 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0925.g37025 ⟨trivial, a37024, trivial, trivial⟩

theorem a37026 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37026 ⟨trivial, a37025, trivial⟩

theorem a37027 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0925.g37027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37028 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0925.g37028 ⟨a37027, a37026, trivial, trivial, trivial, trivial, a37022, trivial⟩

theorem a37029 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0925.g37029 ⟨a37028, a37020, a37010, trivial⟩

theorem a37030 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37030 ⟨trivial, trivial, trivial⟩

theorem a37031 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37031 ⟨trivial, a37030, trivial⟩

theorem a37032 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37032 ⟨trivial, a37031, trivial⟩

theorem a37033 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0925.g37033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0925.g37034 ⟨a37033, a37032, trivial, trivial, trivial, trivial⟩

theorem a37035 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0925.g37035 ⟨a37034, trivial, trivial⟩

theorem a37036 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37036 ⟨trivial, trivial, trivial⟩

theorem a37037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0925.g37037 ⟨trivial, trivial, a37036, trivial⟩

theorem a37038 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0925.g37038 ⟨trivial, trivial, trivial⟩

theorem a37039 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0925.g37039 ⟨trivial, a37038, trivial⟩

theorem a37040 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37040 ⟨trivial, a37039, trivial⟩

theorem a37041 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0926.g37041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37042 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0926.g37042 ⟨a37041, a37040, trivial, trivial, a37037, trivial⟩

theorem a37043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0926.g37043 ⟨a37042, trivial, trivial⟩

theorem a37044 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37044 ⟨trivial, a37043, trivial⟩

theorem a37045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0926.g37045 ⟨trivial, trivial, trivial, trivial⟩

theorem a37046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0926.g37046 ⟨trivial, trivial, trivial⟩

theorem a37047 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37047 ⟨trivial, a37046, trivial⟩

theorem a37048 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0926.g37048 ⟨trivial, a37047, trivial, trivial⟩

theorem a37049 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37049 ⟨trivial, a37048, trivial⟩

theorem a37050 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0926.g37050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37051 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0926.g37051 ⟨a37050, a37049, trivial, trivial, trivial, a37045, trivial⟩

theorem a37052 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0926.g37052 ⟨a37051, a37044, a37035, trivial⟩

theorem a37053 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37053 ⟨trivial, a37052, trivial⟩

theorem a37054 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0926.g37054 ⟨trivial, trivial, trivial⟩

theorem a37055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37055 ⟨trivial, a37054, trivial⟩

theorem a37056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37056 ⟨trivial, a37055, trivial⟩

theorem a37057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37057 ⟨trivial, a37056, trivial⟩

theorem a37058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37058 ⟨trivial, a37057, trivial⟩

theorem a37059 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0926.g37059 ⟨trivial, a37058, trivial, trivial⟩

theorem a37060 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0926.g37060 ⟨trivial, trivial, trivial⟩

theorem a37061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37061 ⟨trivial, a37060, trivial⟩

theorem a37062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37062 ⟨trivial, a37061, trivial⟩

theorem a37063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37063 ⟨trivial, a37062, trivial⟩

theorem a37064 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37064 ⟨trivial, a37063, trivial⟩

theorem a37065 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0926.g37065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37066 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0926.g37066 ⟨a37065, a37064, trivial, trivial⟩

theorem a37067 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37067 ⟨trivial, a37066, trivial⟩

theorem a37068 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0926.g37068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37069 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0926.g37069 ⟨a37068, a37067, trivial, a37059, trivial⟩

theorem a37070 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0926.g37070 ⟨trivial, trivial, trivial, trivial⟩

theorem a37071 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37071 ⟨trivial, a37070, trivial⟩

theorem a37072 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0926.g37072 ⟨trivial, a37071, trivial, trivial⟩

theorem a37073 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37073 ⟨trivial, a37072, trivial⟩

theorem a37074 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0926.g37074 ⟨trivial, a37073, trivial, trivial⟩

theorem a37075 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0926.g37075 ⟨trivial, trivial, trivial⟩

theorem a37076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37076 ⟨trivial, a37075, trivial⟩

theorem a37077 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0926.g37077 ⟨trivial, a37076, trivial⟩

theorem a37078 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0926.g37078 ⟨trivial, a37077, trivial, trivial⟩

theorem a37079 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0926.g37079 ⟨trivial, trivial, trivial⟩

theorem a37080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37080 ⟨trivial, a37079, trivial⟩

theorem a37081 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37081 ⟨trivial, a37080, trivial⟩

theorem a37082 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0927.g37082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37083 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0927.g37083 ⟨a37082, a37081, trivial, trivial⟩

theorem a37084 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37084 ⟨trivial, a37083, trivial⟩

theorem a37085 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0927.g37085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37086 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0927.g37086 ⟨a37085, a37084, trivial, a37078, trivial⟩

theorem a37087 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37087 ⟨trivial, a37086, trivial⟩

theorem a37088 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0927.g37088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0927.g37089 ⟨trivial, trivial, trivial, trivial⟩

theorem a37090 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0927.g37090 ⟨a37089, trivial⟩

theorem a37091 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0927.g37091 ⟨trivial, a37090, trivial, trivial⟩

theorem a37092 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37092 ⟨trivial, a37091, trivial⟩

theorem a37093 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0927.g37093 ⟨trivial, trivial, trivial, trivial⟩

theorem a37094 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0927.g37094 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37095 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37095 ⟨trivial, a37094, trivial⟩

theorem a37096 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0927.g37096 ⟨trivial, a37095, trivial, trivial, trivial, trivial⟩

theorem a37097 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37097 ⟨trivial, a37096, trivial⟩

theorem a37098 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0927.g37098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37099 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block0927.g37099 ⟨a37098, a37097, trivial, a37093, a37092, trivial, trivial, trivial, a37088, trivial⟩

theorem a37100 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0927.g37100 ⟨a37099, a37087, trivial, a37074, trivial, trivial, trivial, a37069, trivial⟩

theorem a37101 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0927.g37101 ⟨a37100, a37053, trivial, trivial, trivial, a37029, trivial⟩

theorem a37102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0927.g37102 ⟨a37101, a37001, a36979, trivial⟩

theorem a37103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0927.g37103 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0927.g37104 ⟨a37103, trivial, trivial⟩

theorem a37105 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0927.g37105 ⟨trivial, trivial, trivial, trivial⟩

theorem a37106 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37106 ⟨trivial, a37105, trivial⟩

theorem a37107 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0927.g37107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37108 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0927.g37108 ⟨a37107, a37106, trivial, trivial, trivial⟩

theorem a37109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0927.g37109 ⟨a37108, a37104, trivial⟩

theorem a37110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0927.g37110 ⟨trivial, trivial, trivial⟩

theorem a37111 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0927.g37111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37112 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0927.g37112 ⟨a37111, trivial, trivial, a37110, trivial⟩

theorem a37113 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0927.g37113 ⟨a37112, a37109, trivial⟩

theorem a37114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0927.g37114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37115 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0927.g37115 ⟨a37114, trivial, trivial⟩

theorem a37116 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0927.g37116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0927.g37117 ⟨a37116, trivial, a37115, trivial⟩

theorem a37118 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0927.g37118 ⟨trivial, trivial, trivial, trivial⟩

theorem a37119 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0927.g37119 ⟨trivial, a37118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
