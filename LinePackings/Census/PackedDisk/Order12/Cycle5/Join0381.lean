module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1524
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1525
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1526
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1527
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0380

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60960 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60960 ⟨trivial, a60959, trivial⟩

theorem a60961 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1524.g60961 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60962 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1524.g60962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60963 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60963 ⟨trivial, a60962, trivial⟩

theorem a60964 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1524.g60964 ⟨trivial, a60963, trivial, trivial, a60961, trivial⟩

theorem a60965 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1524.g60965 ⟨trivial, trivial, trivial, trivial⟩

theorem a60966 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60966 ⟨trivial, a60965, trivial⟩

theorem a60967 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1524.g60967 ⟨trivial, a60966, trivial, trivial, trivial, trivial⟩

theorem a60968 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1524.g60968 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60969 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60969 ⟨trivial, a60968, trivial⟩

theorem a60970 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1524.g60970 ⟨trivial, a60969, trivial, a60967, trivial⟩

theorem a60971 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60971 ⟨trivial, a60970, trivial⟩

theorem a60972 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1524.g60972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60973 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1524.g60973 ⟨a60972, a60971, trivial, trivial, trivial, trivial, trivial, a60964, trivial⟩

theorem a60974 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1524.g60974 ⟨a60973, a60960, trivial, trivial, trivial, trivial, a60944, trivial⟩

theorem a60975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1524.g60975 ⟨a60974, a60929, trivial, trivial, a60896, trivial⟩

theorem a60976 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1524.g60976 ⟨a60975, a60857, trivial⟩

theorem a60977 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1524.g60977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60978 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1524.g60978 ⟨a60977, trivial, trivial⟩

theorem a60979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60979 ⟨trivial, a60978, trivial⟩

theorem a60980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1524.g60980 ⟨trivial, trivial, trivial, trivial⟩

theorem a60981 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1524.g60981 ⟨trivial, trivial, trivial⟩

theorem a60982 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60982 ⟨trivial, a60981, trivial⟩

theorem a60983 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1524.g60983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60984 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1524.g60984 ⟨a60983, a60982, trivial, trivial, a60980, trivial⟩

theorem a60985 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1524.g60985 ⟨a60984, a60979, trivial⟩

theorem a60986 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60986 ⟨trivial, a60985, trivial⟩

theorem a60987 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1524.g60987 ⟨a60986, a60976, trivial⟩

theorem a60988 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1524.g60988 ⟨trivial, trivial, trivial⟩

theorem a60989 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1524.g60989 ⟨trivial, a60988, trivial, trivial, trivial⟩

theorem a60990 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1524.g60990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60991 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1524.g60991 ⟨a60990, a60989, trivial⟩

theorem a60992 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60992 ⟨trivial, a60991, trivial⟩

theorem a60993 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1524.g60993 ⟨trivial, trivial, trivial⟩

theorem a60994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1524.g60994 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60995 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60995 ⟨trivial, a60994, trivial⟩

theorem a60996 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1524.g60996 ⟨trivial, a60995, trivial, trivial⟩

theorem a60997 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1524.g60997 ⟨trivial, a60996, trivial⟩

theorem a60998 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1524.g60998 ⟨trivial, a60997, trivial, trivial, trivial, trivial, a60993, trivial⟩

theorem a60999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1524.g60999 ⟨a60998, a60992, trivial, trivial, trivial⟩

theorem a61000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1525.g61000 ⟨a60999, trivial, trivial⟩

theorem a61001 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1525.g61001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1525.g61002 ⟨a61001, trivial, trivial, trivial, trivial⟩

theorem a61003 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1525.g61003 ⟨a61002, a61000, trivial⟩

theorem a61004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1525.g61004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1525.g61005 ⟨a61004, trivial, trivial⟩

theorem a61006 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1525.g61006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1525.g61007 ⟨a61006, trivial, a61005, trivial⟩

theorem a61008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1525.g61008 ⟨trivial, trivial, trivial, trivial⟩

theorem a61009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1525.g61009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1525.g61010 ⟨a61009, a61008, trivial⟩

theorem a61011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1525.g61011 ⟨trivial, a61010, trivial⟩

theorem a61012 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1525.g61012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61013 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1525.g61013 ⟨a61012, a61011, trivial, trivial⟩

theorem a61014 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1525.g61014 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61015 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1525.g61015 ⟨a61014, a61013, trivial⟩

theorem a61016 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1525.g61016 ⟨trivial, a61015, trivial⟩

theorem a61017 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1525.g61017 ⟨trivial, trivial, trivial, trivial⟩

theorem a61018 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1525.g61018 ⟨trivial, trivial, trivial, a61017, trivial⟩

theorem a61019 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1525.g61019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61020 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1525.g61020 ⟨trivial, trivial, a61019, trivial⟩

theorem a61021 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1525.g61021 ⟨trivial, a61020, trivial⟩

theorem a61022 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1525.g61022 ⟨trivial, a61021, trivial, trivial, trivial, trivial, trivial, a61018, trivial⟩

theorem a61023 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1525.g61023 ⟨a61022, a61016, trivial, trivial, a61007, trivial⟩

theorem a61024 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1525.g61024 ⟨a61023, a61003, trivial⟩

theorem a61025 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1525.g61025 ⟨trivial, trivial, trivial⟩

theorem a61026 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1525.g61026 ⟨a61025, trivial⟩

theorem a61027 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1525.g61027 ⟨a61026, trivial, trivial⟩

theorem a61028 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1525.g61028 ⟨trivial, trivial, trivial, trivial⟩

theorem a61029 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1525.g61029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61030 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1525.g61030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61031 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1525.g61031 ⟨trivial, trivial, trivial, trivial, trivial, a61030, trivial⟩

theorem a61032 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1525.g61032 ⟨a61031, a61029, trivial⟩

theorem a61033 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1525.g61033 ⟨trivial, a61032, trivial⟩

theorem a61034 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1525.g61034 ⟨trivial, trivial, trivial⟩

theorem a61035 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1525.g61035 ⟨trivial, trivial, trivial, trivial⟩

theorem a61036 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1525.g61036 ⟨trivial, a61035, trivial⟩

theorem a61037 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1525.g61037 ⟨trivial, a61036, trivial, trivial, trivial, trivial, a61034, trivial⟩

theorem a61038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1525.g61038 ⟨a61037, a61033, a61028, trivial, trivial, trivial⟩

theorem a61039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1525.g61039 ⟨a61038, trivial, trivial⟩

theorem a61040 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1526.g61040 ⟨trivial, trivial, trivial⟩

theorem a61041 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61041 ⟨trivial, a61040, trivial⟩

theorem a61042 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1526.g61042 ⟨trivial, a61041, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1526.g61043 ⟨a61042, trivial, trivial⟩

theorem a61044 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1526.g61044 ⟨trivial, trivial, trivial, trivial⟩

theorem a61045 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1526.g61045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1526.g61046 ⟨a61045, a61044, trivial⟩

theorem a61047 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61047 ⟨trivial, a61046, trivial⟩

theorem a61048 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1526.g61048 ⟨trivial, trivial, trivial⟩

theorem a61049 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1526.g61049 ⟨trivial, a61048, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61050 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1526.g61050 ⟨a61049, a61047, trivial, trivial⟩

theorem a61051 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61051 ⟨trivial, a61050, trivial⟩

theorem a61052 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1526.g61052 ⟨trivial, trivial, trivial, trivial⟩

theorem a61053 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1526.g61053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61054 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61054 ⟨trivial, a61053, trivial⟩

theorem a61055 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1526.g61055 ⟨trivial, a61054, trivial, trivial, trivial, trivial, a61052, trivial⟩

theorem a61056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1526.g61056 ⟨a61055, a61051, trivial, trivial, a61043, trivial⟩

theorem a61057 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1526.g61057 ⟨a61056, a61039, trivial⟩

theorem a61058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1526.g61058 ⟨trivial, trivial, trivial⟩

theorem a61059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1526.g61059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1526.g61060 ⟨a61059, a61058, trivial⟩

theorem a61061 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1526.g61061 ⟨trivial, trivial, trivial, trivial⟩

theorem a61062 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61062 ⟨trivial, a61061, trivial⟩

theorem a61063 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61063 ⟨trivial, a61062, trivial⟩

theorem a61064 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1526.g61064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61065 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1526.g61065 ⟨a61064, trivial, trivial⟩

theorem a61066 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61066 ⟨trivial, a61065, trivial⟩

theorem a61067 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1526.g61067 ⟨trivial, trivial, trivial, trivial⟩

theorem a61068 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1526.g61068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a61067, trivial⟩

theorem a61069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1526.g61069 ⟨a61068, a61066, a61063, trivial, trivial, a61060, trivial⟩

theorem a61070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1526.g61070 ⟨a61069, trivial, trivial⟩

theorem a61071 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1526.g61071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1526.g61072 ⟨a61071, trivial, trivial⟩

theorem a61073 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61073 ⟨trivial, a61072, trivial⟩

theorem a61074 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1526.g61074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1526.g61075 ⟨a61074, a61073, trivial, trivial⟩

theorem a61076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1526.g61076 ⟨trivial, trivial, trivial⟩

theorem a61077 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61077 ⟨trivial, a61076, trivial⟩

theorem a61078 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1526.g61078 ⟨trivial, a61077, trivial, trivial⟩

theorem a61079 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1526.g61079 ⟨trivial, a61078, trivial⟩

theorem a61080 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1527.g61080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61081 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1527.g61081 ⟨a61080, a61079, trivial, trivial, a61075, trivial⟩

theorem a61082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1527.g61082 ⟨a61081, a61070, trivial⟩

theorem a61083 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61083 ⟨trivial, a61082, trivial⟩

theorem a61084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1527.g61084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61085 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1527.g61085 ⟨a61084, trivial, trivial⟩

theorem a61086 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1527.g61086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61087 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1527.g61087 ⟨a61086, trivial, trivial⟩

theorem a61088 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61088 ⟨trivial, a61087, trivial⟩

theorem a61089 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1527.g61089 ⟨trivial, trivial, trivial, trivial⟩

theorem a61090 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1527.g61090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a61089, trivial⟩

theorem a61091 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1527.g61091 ⟨a61090, a61088, a61085, trivial⟩

theorem a61092 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1527.g61092 ⟨trivial, trivial, trivial⟩

theorem a61093 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1527.g61093 ⟨trivial, trivial, a61092, trivial⟩

theorem a61094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1527.g61094 ⟨trivial, trivial, trivial, trivial⟩

theorem a61095 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1527.g61095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1527.g61096 ⟨a61095, a61094, trivial⟩

theorem a61097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61097 ⟨trivial, a61096, trivial⟩

theorem a61098 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1527.g61098 ⟨trivial, trivial, trivial, trivial⟩

theorem a61099 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61099 ⟨trivial, a61098, trivial⟩

theorem a61100 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1527.g61100 ⟨trivial, a61099, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61101 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1527.g61101 ⟨a61100, a61097, trivial, trivial⟩

theorem a61102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1527.g61102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1527.g61103 ⟨a61102, trivial, trivial⟩

theorem a61104 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61104 ⟨trivial, a61103, trivial⟩

theorem a61105 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1527.g61105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61106 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1527.g61106 ⟨a61105, a61104, trivial, trivial⟩

theorem a61107 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61107 ⟨trivial, a61106, trivial⟩

theorem a61108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1527.g61108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61109 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1527.g61109 ⟨trivial, trivial, trivial, trivial, trivial, a61108, trivial⟩

theorem a61110 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1527.g61110 ⟨a61109, a61107, a61101, trivial⟩

theorem a61111 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61111 ⟨trivial, a61110, trivial⟩

theorem a61112 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1527.g61112 ⟨trivial, trivial, trivial, trivial⟩

theorem a61113 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1527.g61113 ⟨trivial, trivial, trivial, a61112, trivial⟩

theorem a61114 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1527.g61114 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1527.g61115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61116 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61116 ⟨trivial, a61115, trivial⟩

theorem a61117 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1527.g61117 ⟨trivial, a61116, trivial, a61114, trivial⟩

theorem a61118 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1527.g61118 ⟨trivial, a61117, trivial⟩

theorem a61119 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1527.g61119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
