module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2324
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2325
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2326
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2327
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0577
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0579
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0580

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92960 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2324.g92960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92961 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2324.g92961 ⟨trivial, trivial, trivial⟩

theorem a92962 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2324.g92962 ⟨trivial, a92961, trivial, trivial⟩

theorem a92963 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92964 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2324.g92964 ⟨trivial, a92963, trivial⟩

theorem a92965 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2324.g92965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92966 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block2324.g92966 ⟨a92965, a92964, a92962, a92960, a92959, trivial, trivial, trivial, a92957, trivial⟩

theorem a92967 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2324.g92967 ⟨a92966, trivial, a92953, trivial, trivial⟩

theorem a92968 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92969 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2324.g92969 ⟨trivial, a92968, trivial⟩

theorem a92970 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2324.g92970 ⟨a92969, a92967, trivial⟩

theorem a92971 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2324.g92971 ⟨trivial, trivial, trivial, trivial⟩

theorem a92972 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2324.g92972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92973 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 13 Block2324.g92973 ⟨a92972, trivial, trivial, a92971, trivial, trivial⟩

theorem a92974 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92974 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92975 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92976 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2324.g92976 ⟨trivial, trivial, a92975, trivial⟩

theorem a92977 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92978 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92979 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2324.g92979 ⟨trivial, a92978, trivial⟩

theorem a92980 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2324.g92980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92981 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2324.g92981 ⟨a92980, a92979, trivial, a92977, trivial, trivial⟩

theorem a92982 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2324.g92982 ⟨trivial, a92981, trivial⟩

theorem a92983 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2324.g92983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92984 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2324.g92984 ⟨a92983, a92982, a92976, trivial, a92974, trivial, trivial, trivial, a92973, trivial⟩

theorem a92985 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2324.g92985 ⟨a92984, a92970, a92947, a92941, trivial, trivial⟩

theorem a92986 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2324.g92986 ⟨trivial, trivial, trivial, trivial⟩

theorem a92987 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2324.g92987 ⟨a92986, trivial, trivial⟩

theorem a92988 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2324.g92988 ⟨trivial, trivial, trivial, trivial⟩

theorem a92989 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2324.g92989 ⟨trivial, trivial, a92988, trivial⟩

theorem a92990 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2324.g92990 ⟨trivial, trivial, trivial, trivial⟩

theorem a92991 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2324.g92991 ⟨trivial, a92990, trivial⟩

theorem a92992 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2324.g92992 ⟨trivial, a92991, a92989, trivial⟩

theorem a92993 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2324.g92993 ⟨trivial, trivial, trivial⟩

theorem a92994 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2324.g92994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2324.g92995 ⟨a92994, trivial, a92993, trivial, trivial⟩

theorem a92996 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2324.g92996 ⟨trivial, trivial, a92995, trivial⟩

theorem a92997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2324.g92997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92998 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2324.g92998 ⟨trivial, trivial, trivial, trivial⟩

theorem a92999 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2324.g92999 ⟨trivial, a92998, a92997, trivial⟩

theorem a93000 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2325.g93000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93001 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2325.g93001 ⟨a93000, trivial, trivial, trivial⟩

theorem a93002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2325.g93002 ⟨trivial, trivial, trivial, trivial⟩

theorem a93003 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2325.g93003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93002, trivial⟩

theorem a93004 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2325.g93004 ⟨a93003, trivial, trivial, trivial⟩

theorem a93005 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93005 ⟨trivial, a93004, trivial⟩

theorem a93006 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2325.g93006 ⟨trivial, a93005, a93001, trivial⟩

theorem a93007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2325.g93007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93008 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93008 ⟨trivial, a93007, trivial⟩

theorem a93009 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2325.g93009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93010 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2325.g93010 ⟨a93009, trivial, a93008, trivial, trivial⟩

theorem a93011 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2325.g93011 ⟨trivial, trivial, trivial, trivial⟩

theorem a93012 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2325.g93012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93013 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2325.g93013 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93014 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93014 ⟨trivial, a93013, trivial⟩

theorem a93015 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2325.g93015 ⟨trivial, a93014, a93012, trivial⟩

theorem a93016 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2325.g93016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93017 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93017 ⟨trivial, a93016, trivial⟩

theorem a93018 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2325.g93018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93019 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2325.g93019 ⟨a93018, a93017, a93015, trivial, a93011, trivial, trivial, trivial, a93010, trivial⟩

theorem a93020 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block2325.g93020 ⟨a93019, trivial, a93006, a92999, trivial, trivial⟩

theorem a93021 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2325.g93021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93022 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93022 ⟨trivial, a93021, trivial⟩

theorem a93023 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2325.g93023 ⟨a93022, a93020, trivial⟩

theorem a93024 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2325.g93024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93025 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2325.g93025 ⟨a93024, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93026 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2325.g93026 ⟨trivial, trivial, trivial, trivial⟩

theorem a93027 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2325.g93027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93028 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93028 ⟨trivial, a93027, trivial⟩

theorem a93029 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2325.g93029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93030 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2325.g93030 ⟨a93029, a93028, trivial, trivial, trivial, trivial, trivial⟩

theorem a93031 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93031 ⟨trivial, a93030, trivial⟩

theorem a93032 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2325.g93032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93033 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2325.g93033 ⟨a93032, a93031, a93026, trivial, trivial, trivial, trivial, a93025, trivial⟩

theorem a93034 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2325.g93034 ⟨a93033, a93023, a92996, a92992, trivial, trivial⟩

theorem a93035 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2325.g93035 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93036 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93036 ⟨trivial, a93035, trivial⟩

theorem a93037 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2325.g93037 ⟨trivial, a93036, trivial, trivial, trivial, trivial⟩

theorem a93038 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2325.g93038 ⟨trivial, a93037, trivial⟩

theorem a93039 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2325.g93039 ⟨a93038, a93034, trivial⟩

theorem a93040 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2326.g93040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93041 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2326.g93041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93042 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93042 ⟨trivial, trivial, trivial, trivial⟩

theorem a93043 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2326.g93043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93044 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93044 ⟨trivial, trivial, trivial, trivial⟩

theorem a93045 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2326.g93045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93046 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block2326.g93046 ⟨a93045, trivial, a93044, a93043, trivial, trivial⟩

theorem a93047 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2326.g93047 ⟨trivial, a93046, trivial⟩

theorem a93048 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2326.g93048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93049 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 1 Block2326.g93049 ⟨a93048, a93047, a93042, a93041, a93040, trivial, trivial⟩

theorem a93050 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2326.g93050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93051 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2326.g93051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93052 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2326.g93052 ⟨trivial, trivial, a93051, trivial⟩

theorem a93053 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2326.g93053 ⟨trivial, trivial, trivial⟩

theorem a93054 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2326.g93054 ⟨trivial, a93053, trivial, trivial⟩

theorem a93055 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2326.g93055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93056 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 23 Block2326.g93056 ⟨a93055, trivial, a93054, trivial, trivial, trivial, trivial⟩

theorem a93057 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2326.g93057 ⟨trivial, a93056, trivial⟩

theorem a93058 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2326.g93058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93059 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2326.g93059 ⟨a93058, a93057, a93052, a93050, trivial, trivial, trivial⟩

theorem a93060 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2326.g93060 ⟨trivial, a93059, trivial⟩

theorem a93061 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2326.g93061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93062 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2326.g93062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93063 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2326.g93063 ⟨a93062, trivial⟩

theorem a93064 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2326.g93064 ⟨a93063, trivial, trivial, trivial, trivial, trivial, a93061, trivial⟩

theorem a93065 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2326.g93065 ⟨a93064, a93060, trivial, trivial, trivial, trivial, trivial, a93049, trivial⟩

theorem a93066 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2326.g93066 ⟨a93065, a93039, a92987, trivial, trivial, trivial, a92985, trivial⟩

theorem a93067 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2326.g93067 ⟨a93066, a92930, trivial, trivial, a92743, trivial⟩

theorem a93068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2326.g93068 ⟨a93067, a92413, trivial⟩

theorem a93069 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2326.g93069 ⟨a93068, trivial⟩

theorem a93070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2326.g93070 ⟨trivial, trivial, trivial⟩

theorem a93071 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93071 ⟨trivial, trivial, trivial, trivial⟩

theorem a93072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2326.g93072 ⟨a93071, trivial, trivial⟩

theorem a93073 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2326.g93073 ⟨trivial, trivial, trivial⟩

theorem a93074 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93074 ⟨trivial, trivial, trivial, trivial⟩

theorem a93075 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93075 ⟨trivial, trivial, trivial, trivial⟩

theorem a93076 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2326.g93076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93075, trivial⟩

theorem a93077 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2326.g93077 ⟨a93076, a93074, a93073, trivial⟩

theorem a93078 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2326.g93078 ⟨trivial, a93077, trivial⟩

theorem a93079 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2326.g93079 ⟨trivial, trivial, trivial, trivial⟩

theorem a93080 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2327.g93080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93081 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93081 ⟨trivial, a93080, trivial⟩

theorem a93082 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2327.g93082 ⟨trivial, a93081, trivial, trivial, trivial, a93079, trivial⟩

theorem a93083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2327.g93083 ⟨a93082, a93078, trivial, trivial, trivial, trivial⟩

theorem a93084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2327.g93084 ⟨a93083, a93072, a93070, trivial⟩

theorem a93085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93085 ⟨trivial, trivial, trivial⟩

theorem a93086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93086 ⟨trivial, trivial, trivial⟩

theorem a93087 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93087 ⟨trivial, trivial, trivial⟩

theorem a93088 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93088 ⟨trivial, a93087, trivial⟩

theorem a93089 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93089 ⟨trivial, a93088, trivial⟩

theorem a93090 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2327.g93090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93091 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2327.g93091 ⟨a93090, a93089, trivial, trivial, trivial, a93086, trivial⟩

theorem a93092 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2327.g93092 ⟨a93091, a93085, trivial, trivial⟩

theorem a93093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2327.g93093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93094 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2327.g93094 ⟨a93093, trivial, trivial⟩

theorem a93095 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93095 ⟨trivial, trivial, trivial⟩

theorem a93096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93096 ⟨trivial, a93095, trivial⟩

theorem a93097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93097 ⟨trivial, a93096, trivial⟩

theorem a93098 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93098 ⟨trivial, trivial, trivial⟩

theorem a93099 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2327.g93099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93100 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2327.g93100 ⟨a93099, trivial, a93098, trivial⟩

theorem a93101 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93101 ⟨trivial, trivial, trivial⟩

theorem a93102 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93102 ⟨trivial, a93101, trivial⟩

theorem a93103 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93103 ⟨trivial, trivial, trivial⟩

theorem a93104 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93104 ⟨trivial, a93103, trivial⟩

theorem a93105 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2327.g93105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93106 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2327.g93106 ⟨trivial, trivial, trivial, trivial, trivial, a93105, trivial⟩

theorem a93107 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2327.g93107 ⟨a93106, a93104, a93102, trivial, trivial, a93100, trivial⟩

theorem a93108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2327.g93108 ⟨a93107, a93097, a93094, trivial⟩

theorem a93109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93109 ⟨trivial, a93108, trivial⟩

theorem a93110 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2327.g93110 ⟨trivial, trivial, trivial, trivial⟩

theorem a93111 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2327.g93111 ⟨a93110, a93109, trivial⟩

theorem a93112 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93112 ⟨trivial, trivial, trivial⟩

theorem a93113 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93113 ⟨trivial, trivial, trivial⟩

theorem a93114 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2327.g93114 ⟨trivial, trivial, trivial⟩

theorem a93115 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93115 ⟨trivial, a93114, trivial⟩

theorem a93116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2327.g93116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93117 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2327.g93117 ⟨trivial, a93116, trivial⟩

theorem a93118 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2327.g93118 ⟨trivial, trivial, a93117, trivial⟩

theorem a93119 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2327.g93119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
