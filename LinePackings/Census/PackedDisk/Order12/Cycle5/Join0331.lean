module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1324
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1325
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1326
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1327
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0330

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52960 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52960 ⟨trivial, a52959, trivial⟩

theorem a52961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1324.g52961 ⟨trivial, a52960, trivial, trivial, trivial, trivial⟩

theorem a52962 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1324.g52962 ⟨a52961, trivial, trivial⟩

theorem a52963 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52963 ⟨trivial, a52962, trivial⟩

theorem a52964 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52964 ⟨trivial, trivial, trivial, trivial⟩

theorem a52965 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52965 ⟨trivial, a52964, trivial⟩

theorem a52966 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52966 ⟨trivial, a52965, trivial⟩

theorem a52967 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1324.g52967 ⟨trivial, a52966, trivial, trivial, trivial, trivial⟩

theorem a52968 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1324.g52968 ⟨a52967, a52963, trivial⟩

theorem a52969 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52969 ⟨trivial, a52968, trivial⟩

theorem a52970 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1324.g52970 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52971 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1324.g52971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52972 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1324.g52972 ⟨trivial, trivial, trivial, a52971, trivial⟩

theorem a52973 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52973 ⟨trivial, trivial, trivial, trivial⟩

theorem a52974 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52974 ⟨trivial, a52973, trivial⟩

theorem a52975 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1324.g52975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52976 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 110 Block1324.g52976 ⟨a52975, a52974, trivial, trivial, a52972, trivial, trivial, trivial, a52970, trivial⟩

theorem a52977 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1324.g52977 ⟨a52976, a52969, a52958, trivial, trivial, a52957, trivial⟩

theorem a52978 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1324.g52978 ⟨a52977, a52951, trivial⟩

theorem a52979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1324.g52979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52980 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1324.g52980 ⟨a52979, trivial, trivial⟩

theorem a52981 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52981 ⟨trivial, trivial, trivial, trivial⟩

theorem a52982 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1324.g52982 ⟨trivial, a52981, trivial⟩

theorem a52983 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1324.g52983 ⟨trivial, a52982, trivial, trivial, trivial, trivial⟩

theorem a52984 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1324.g52984 ⟨a52983, a52980, trivial⟩

theorem a52985 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52985 ⟨trivial, trivial, trivial, trivial⟩

theorem a52986 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1324.g52986 ⟨a52985, trivial, a52984, trivial⟩

theorem a52987 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1324.g52987 ⟨trivial, trivial, trivial⟩

theorem a52988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1324.g52988 ⟨a52987, trivial⟩

theorem a52989 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1324.g52989 ⟨trivial, trivial, trivial⟩

theorem a52990 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1324.g52990 ⟨a52989, trivial⟩

theorem a52991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1324.g52991 ⟨trivial, a52990, a52988, trivial⟩

theorem a52992 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1324.g52992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52993 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1324.g52993 ⟨trivial, trivial, a52992, trivial⟩

theorem a52994 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1324.g52994 ⟨a52993, trivial⟩

theorem a52995 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1324.g52995 ⟨trivial, a52994, trivial, trivial, trivial, trivial⟩

theorem a52996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1324.g52996 ⟨a52995, a52991, trivial, trivial⟩

theorem a52997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1324.g52997 ⟨a52996, trivial⟩

theorem a52998 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52998 ⟨trivial, trivial, trivial, trivial⟩

theorem a52999 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1324.g52999 ⟨trivial, trivial, trivial, trivial⟩

theorem a53000 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53000 ⟨trivial, a52999, trivial⟩

theorem a53001 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1325.g53001 ⟨trivial, a53000, a52998, trivial, trivial, trivial, trivial⟩

theorem a53002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1325.g53002 ⟨a53001, trivial, trivial⟩

theorem a53003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1325.g53003 ⟨a53002, a52997, trivial⟩

theorem a53004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1325.g53004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1325.g53005 ⟨a53004, trivial, trivial⟩

theorem a53006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53006 ⟨trivial, a53005, trivial⟩

theorem a53007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1325.g53007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53008 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1325.g53008 ⟨a53007, trivial, trivial⟩

theorem a53009 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53009 ⟨trivial, a53008, trivial⟩

theorem a53010 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53010 ⟨trivial, a53009, trivial⟩

theorem a53011 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1325.g53011 ⟨trivial, trivial, trivial, trivial⟩

theorem a53012 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1325.g53012 ⟨trivial, trivial, trivial, trivial⟩

theorem a53013 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53013 ⟨trivial, a53012, trivial⟩

theorem a53014 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 87 Block1325.g53014 ⟨trivial, a53013, trivial, a53011, trivial, trivial, trivial, trivial⟩

theorem a53015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1325.g53015 ⟨a53014, a53010, trivial, trivial, a53006, trivial⟩

theorem a53016 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1325.g53016 ⟨a53015, a53003, trivial⟩

theorem a53017 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1325.g53017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1325.g53018 ⟨a53017, trivial, trivial, trivial, trivial⟩

theorem a53019 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1325.g53019 ⟨a53018, trivial⟩

theorem a53020 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53020 ⟨trivial, a53019, trivial⟩

theorem a53021 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53021 ⟨trivial, a53020, trivial⟩

theorem a53022 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1325.g53022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53023 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1325.g53023 ⟨a53022, trivial⟩

theorem a53024 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53024 ⟨trivial, a53023, trivial⟩

theorem a53025 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1325.g53025 ⟨trivial, trivial, trivial, trivial⟩

theorem a53026 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53026 ⟨trivial, a53025, trivial⟩

theorem a53027 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1325.g53027 ⟨trivial, a53026, a53024, trivial, trivial, trivial, trivial, trivial⟩

theorem a53028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1325.g53028 ⟨a53027, a53021, trivial, trivial, trivial⟩

theorem a53029 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1325.g53029 ⟨a53028, trivial, trivial⟩

theorem a53030 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1325.g53030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53031 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1325.g53031 ⟨a53030, trivial⟩

theorem a53032 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53032 ⟨trivial, a53031, trivial⟩

theorem a53033 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1325.g53033 ⟨trivial, a53032, trivial⟩

theorem a53034 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1325.g53034 ⟨trivial, trivial, a53033, trivial, trivial, trivial, trivial, trivial⟩

theorem a53035 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1325.g53035 ⟨a53034, trivial, trivial, trivial, trivial⟩

theorem a53036 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1325.g53036 ⟨a53035, a53029, trivial⟩

theorem a53037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1325.g53037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53038 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1325.g53038 ⟨a53037, trivial, trivial⟩

theorem a53039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1325.g53039 ⟨trivial, trivial, a53038, trivial⟩

theorem a53040 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1326.g53040 ⟨trivial, trivial, trivial⟩

theorem a53041 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53041 ⟨trivial, a53040, trivial⟩

theorem a53042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1326.g53042 ⟨trivial, trivial, trivial, trivial⟩

theorem a53043 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53043 ⟨trivial, a53042, trivial⟩

theorem a53044 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53044 ⟨trivial, a53043, trivial⟩

theorem a53045 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53045 ⟨trivial, a53044, trivial⟩

theorem a53046 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1326.g53046 ⟨trivial, trivial, trivial, trivial⟩

theorem a53047 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53047 ⟨trivial, a53046, trivial⟩

theorem a53048 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 175 Block1326.g53048 ⟨trivial, a53047, trivial, a53045, trivial, trivial, trivial, trivial, trivial⟩

theorem a53049 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1326.g53049 ⟨a53048, a53041, trivial, trivial, a53039, trivial⟩

theorem a53050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1326.g53050 ⟨a53049, a53036, trivial⟩

theorem a53051 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53051 ⟨trivial, a53050, trivial⟩

theorem a53052 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1326.g53052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1326.g53053 ⟨a53052, trivial, trivial⟩

theorem a53054 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53054 ⟨trivial, a53053, trivial⟩

theorem a53055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1326.g53055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1326.g53056 ⟨a53055, trivial, trivial⟩

theorem a53057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53057 ⟨trivial, a53056, trivial⟩

theorem a53058 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53058 ⟨trivial, a53057, trivial⟩

theorem a53059 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1326.g53059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53060 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1326.g53060 ⟨a53059, a53058, a53054, trivial⟩

theorem a53061 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1326.g53061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1326.g53062 ⟨a53061, trivial, trivial⟩

theorem a53063 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53063 ⟨trivial, a53062, trivial⟩

theorem a53064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1326.g53064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1326.g53065 ⟨a53064, trivial, trivial⟩

theorem a53066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53066 ⟨trivial, a53065, trivial⟩

theorem a53067 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53067 ⟨trivial, a53066, trivial⟩

theorem a53068 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1326.g53068 ⟨trivial, trivial, trivial, trivial⟩

theorem a53069 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53069 ⟨trivial, a53068, trivial⟩

theorem a53070 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1326.g53070 ⟨trivial, a53069, trivial, trivial, trivial, trivial, trivial⟩

theorem a53071 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1326.g53071 ⟨a53070, a53067, a53063, trivial⟩

theorem a53072 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53072 ⟨trivial, a53071, trivial⟩

theorem a53073 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1326.g53073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53074 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1326.g53074 ⟨trivial, trivial, trivial, trivial⟩

theorem a53075 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1326.g53075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53076 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1326.g53076 ⟨trivial, a53075, trivial⟩

theorem a53077 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block1326.g53077 ⟨trivial, a53076, trivial, a53074, trivial, trivial, trivial, a53073, trivial⟩

theorem a53078 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1326.g53078 ⟨a53077, a53072, trivial, trivial, trivial, a53060, trivial⟩

theorem a53079 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1326.g53079 ⟨a53078, a53051, a53016, trivial⟩

theorem a53080 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53080 ⟨trivial, trivial, trivial, trivial⟩

theorem a53081 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53081 ⟨trivial, a53080, trivial⟩

theorem a53082 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1327.g53082 ⟨a53081, a53079, trivial⟩

theorem a53083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53083 ⟨trivial, trivial, trivial, trivial⟩

theorem a53084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1327.g53084 ⟨a53083, trivial⟩

theorem a53085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53085 ⟨trivial, a53084, trivial⟩

theorem a53086 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53086 ⟨trivial, a53085, trivial⟩

theorem a53087 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1327.g53087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1327.g53088 ⟨a53087, trivial, trivial⟩

theorem a53089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53089 ⟨trivial, a53088, trivial⟩

theorem a53090 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1327.g53090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53091 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1327.g53091 ⟨a53090, a53089, trivial⟩

theorem a53092 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53092 ⟨trivial, a53091, trivial⟩

theorem a53093 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1327.g53093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53094 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1327.g53094 ⟨a53093, a53092, a53086, trivial⟩

theorem a53095 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1327.g53095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53096 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53096 ⟨trivial, trivial, trivial, trivial⟩

theorem a53097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53097 ⟨trivial, trivial, trivial, trivial⟩

theorem a53098 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53098 ⟨trivial, a53097, trivial⟩

theorem a53099 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1327.g53099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53100 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1327.g53100 ⟨a53099, a53098, a53096, trivial⟩

theorem a53101 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1327.g53101 ⟨trivial, trivial, a53100, trivial⟩

theorem a53102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1327.g53102 ⟨trivial, trivial, trivial⟩

theorem a53103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1327.g53103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53104 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1327.g53104 ⟨a53103, trivial, trivial⟩

theorem a53105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53105 ⟨trivial, a53104, trivial⟩

theorem a53106 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53106 ⟨trivial, a53105, trivial⟩

theorem a53107 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1327.g53107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53108 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1327.g53108 ⟨a53107, a53106, a53102, trivial⟩

theorem a53109 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53109 ⟨trivial, trivial, trivial, trivial⟩

theorem a53110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1327.g53110 ⟨trivial, a53109, trivial, trivial, trivial, trivial⟩

theorem a53111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1327.g53111 ⟨a53110, trivial, trivial⟩

theorem a53112 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53112 ⟨trivial, a53111, trivial⟩

theorem a53113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1327.g53113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1327.g53114 ⟨a53113, trivial, trivial⟩

theorem a53115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53115 ⟨trivial, a53114, trivial⟩

theorem a53116 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1327.g53116 ⟨trivial, a53115, trivial⟩

theorem a53117 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1327.g53117 ⟨trivial, trivial, trivial, trivial⟩

theorem a53118 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1327.g53118 ⟨trivial, trivial, a53117, trivial, trivial, trivial, trivial⟩

theorem a53119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1327.g53119 ⟨a53118, a53116, a53112, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
