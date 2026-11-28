module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1024
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1025
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1026
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1027
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0255

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1024.g40960 ⟨trivial, trivial, trivial⟩

theorem a40961 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40961 ⟨trivial, a40960, trivial⟩

theorem a40962 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1024.g40962 ⟨trivial, a40961, trivial, trivial⟩

theorem a40963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1024.g40963 ⟨trivial, trivial, trivial⟩

theorem a40964 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40964 ⟨trivial, a40963, trivial⟩

theorem a40965 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1024.g40965 ⟨trivial, a40964, trivial, trivial⟩

theorem a40966 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40966 ⟨trivial, a40965, trivial⟩

theorem a40967 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1024.g40967 ⟨trivial, a40966, trivial, trivial, a40962, trivial⟩

theorem a40968 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1024.g40968 ⟨a40967, a40959, trivial⟩

theorem a40969 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40969 ⟨trivial, a40968, trivial⟩

theorem a40970 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1024.g40970 ⟨trivial, trivial, trivial, trivial⟩

theorem a40971 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1024.g40971 ⟨trivial, trivial, trivial, trivial⟩

theorem a40972 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1024.g40972 ⟨trivial, trivial, trivial⟩

theorem a40973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1024.g40973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1024.g40974 ⟨a40973, a40972, trivial⟩

theorem a40975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40975 ⟨trivial, a40974, trivial⟩

theorem a40976 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1024.g40976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40977 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1024.g40977 ⟨a40976, a40975, trivial, trivial⟩

theorem a40978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1024.g40978 ⟨trivial, trivial, trivial⟩

theorem a40979 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40979 ⟨trivial, a40978, trivial⟩

theorem a40980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1024.g40980 ⟨trivial, a40979, trivial, trivial⟩

theorem a40981 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40981 ⟨trivial, a40980, trivial⟩

theorem a40982 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1024.g40982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40983 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1024.g40983 ⟨a40982, a40981, a40977, trivial⟩

theorem a40984 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40984 ⟨trivial, a40983, trivial⟩

theorem a40985 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1024.g40985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40986 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1024.g40986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40987 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40987 ⟨trivial, a40986, trivial⟩

theorem a40988 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1024.g40988 ⟨trivial, a40987, trivial, a40985, trivial⟩

theorem a40989 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1024.g40989 ⟨trivial, a40988, trivial⟩

theorem a40990 : GoodAt (mkPar 12 5) tab12 [7, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1024.g40990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40991 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block1024.g40991 ⟨a40990, a40989, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40992 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1024.g40992 ⟨a40991, a40984, a40971, trivial, trivial, a40970, trivial⟩

theorem a40993 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1024.g40993 ⟨a40992, a40969, trivial, trivial, a40950, trivial⟩

theorem a40994 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1024.g40994 ⟨a40993, trivial, trivial⟩

theorem a40995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1024.g40995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1024.g40996 ⟨a40995, trivial, trivial⟩

theorem a40997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1024.g40997 ⟨trivial, trivial, a40996, trivial⟩

theorem a40998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1024.g40998 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40999 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1024.g40999 ⟨a40998, trivial, trivial⟩

theorem a41000 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1025.g41000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41001 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1025.g41001 ⟨a41000, a40999, trivial⟩

theorem a41002 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41002 ⟨trivial, a41001, trivial⟩

theorem a41003 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1025.g41003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1025.g41004 ⟨trivial, trivial, trivial, trivial⟩

theorem a41005 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41005 ⟨trivial, a41004, trivial⟩

theorem a41006 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41006 ⟨trivial, a41005, trivial⟩

theorem a41007 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41007 ⟨trivial, a41006, trivial⟩

theorem a41008 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1025.g41008 ⟨trivial, trivial, trivial, trivial⟩

theorem a41009 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1025.g41009 ⟨trivial, trivial, a41008, trivial⟩

theorem a41010 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41010 ⟨trivial, a41009, trivial⟩

theorem a41011 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1025.g41011 ⟨trivial, trivial, trivial, trivial⟩

theorem a41012 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41012 ⟨trivial, a41011, trivial⟩

theorem a41013 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41013 ⟨trivial, a41012, trivial⟩

theorem a41014 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block1025.g41014 ⟨trivial, trivial, a41013, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1025.g41015 ⟨a41014, a41010, a41007, trivial, trivial, trivial, a41003, trivial⟩

theorem a41016 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1025.g41016 ⟨a41015, a41002, trivial, trivial, a40997, trivial⟩

theorem a41017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1025.g41017 ⟨a41016, trivial, trivial⟩

theorem a41018 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41018 ⟨trivial, a41017, trivial⟩

theorem a41019 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1025.g41019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1025.g41020 ⟨a41019, trivial, trivial, trivial, trivial⟩

theorem a41021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1025.g41021 ⟨a41020, trivial, trivial⟩

theorem a41022 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1025.g41022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1025.g41023 ⟨a41022, a41021, trivial⟩

theorem a41024 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41024 ⟨trivial, a41023, trivial⟩

theorem a41025 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1025.g41025 ⟨trivial, trivial, trivial, trivial⟩

theorem a41026 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41026 ⟨trivial, a41025, trivial⟩

theorem a41027 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1025.g41027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41028 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1025.g41028 ⟨a41027, a41026, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41029 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1025.g41029 ⟨a41028, a41024, trivial, trivial⟩

theorem a41030 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1025.g41030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41031 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1025.g41031 ⟨a41030, trivial, trivial⟩

theorem a41032 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1025.g41032 ⟨trivial, trivial, a41031, trivial⟩

theorem a41033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1025.g41033 ⟨trivial, trivial, trivial⟩

theorem a41034 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1025.g41034 ⟨trivial, trivial, trivial⟩

theorem a41035 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1025.g41035 ⟨trivial, a41034, trivial⟩

theorem a41036 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1025.g41036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1025.g41037 ⟨a41036, a41035, trivial, trivial, a41033, trivial⟩

theorem a41038 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1025.g41038 ⟨a41037, trivial, trivial⟩

theorem a41039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1025.g41039 ⟨trivial, trivial, trivial, trivial⟩

theorem a41040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1026.g41040 ⟨trivial, trivial, trivial, trivial, a41039, trivial⟩

theorem a41041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1026.g41041 ⟨a41040, a41038, trivial⟩

theorem a41042 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41042 ⟨trivial, a41041, trivial⟩

theorem a41043 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1026.g41043 ⟨trivial, trivial, trivial, trivial⟩

theorem a41044 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1026.g41044 ⟨trivial, trivial, trivial⟩

theorem a41045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41045 ⟨trivial, a41044, trivial⟩

theorem a41046 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1026.g41046 ⟨trivial, a41045, trivial, trivial⟩

theorem a41047 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1026.g41047 ⟨trivial, trivial, a41046, trivial⟩

theorem a41048 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41048 ⟨trivial, a41047, trivial⟩

theorem a41049 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1026.g41049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41050 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41050 ⟨trivial, a41049, trivial⟩

theorem a41051 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1026.g41051 ⟨trivial, a41050, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41052 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1026.g41052 ⟨a41051, a41048, trivial, trivial, trivial, a41043, trivial⟩

theorem a41053 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1026.g41053 ⟨a41052, a41042, trivial, trivial⟩

theorem a41054 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41054 ⟨trivial, a41053, trivial⟩

theorem a41055 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1026.g41055 ⟨trivial, trivial, trivial, trivial⟩

theorem a41056 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41056 ⟨trivial, a41055, trivial⟩

theorem a41057 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1026.g41057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41058 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1026.g41058 ⟨a41057, a41056, trivial, trivial, trivial⟩

theorem a41059 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1026.g41059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41060 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1026.g41060 ⟨a41059, trivial, trivial⟩

theorem a41061 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1026.g41061 ⟨trivial, trivial, a41060, trivial⟩

theorem a41062 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41062 ⟨trivial, a41061, trivial⟩

theorem a41063 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1026.g41063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41064 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1026.g41064 ⟨a41063, a41062, trivial, trivial, trivial⟩

theorem a41065 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41065 ⟨trivial, a41064, trivial⟩

theorem a41066 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1026.g41066 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41067 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41067 ⟨trivial, a41066, trivial⟩

theorem a41068 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1026.g41068 ⟨trivial, a41067, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41069 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1026.g41069 ⟨a41068, a41065, trivial, trivial, trivial, trivial, trivial, a41058, trivial⟩

theorem a41070 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1026.g41070 ⟨a41069, a41054, a41032, trivial, trivial, a41029, trivial⟩

theorem a41071 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1026.g41071 ⟨a41070, a41018, a40994, trivial⟩

theorem a41072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1026.g41072 ⟨trivial, trivial, trivial⟩

theorem a41073 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1026.g41073 ⟨trivial, trivial, trivial, trivial⟩

theorem a41074 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41074 ⟨trivial, a41073, trivial⟩

theorem a41075 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1026.g41075 ⟨trivial, a41074, trivial⟩

theorem a41076 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1026.g41076 ⟨trivial, a41075, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41077 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1026.g41077 ⟨a41076, a41072, trivial, trivial, trivial, trivial⟩

theorem a41078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1026.g41078 ⟨a41077, trivial, trivial⟩

theorem a41079 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1026.g41079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1027.g41080 ⟨a41079, trivial, trivial, trivial⟩

theorem a41081 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1027.g41081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41082 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1027.g41082 ⟨a41081, trivial, trivial⟩

theorem a41083 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41083 ⟨trivial, a41082, trivial⟩

theorem a41084 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1027.g41084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41085 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1027.g41085 ⟨a41084, a41083, trivial, trivial, trivial, a41080, trivial⟩

theorem a41086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1027.g41086 ⟨a41085, a41078, trivial⟩

theorem a41087 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41087 ⟨trivial, trivial, trivial⟩

theorem a41088 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41088 ⟨trivial, trivial, trivial⟩

theorem a41089 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41089 ⟨trivial, a41088, trivial⟩

theorem a41090 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41090 ⟨trivial, a41089, trivial⟩

theorem a41091 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1027.g41091 ⟨trivial, trivial, trivial, trivial⟩

theorem a41092 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41092 ⟨trivial, a41091, trivial⟩

theorem a41093 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1027.g41093 ⟨trivial, a41092, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1027.g41094 ⟨a41093, a41090, trivial, trivial, trivial, a41087, trivial⟩

theorem a41095 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1027.g41095 ⟨a41094, trivial, trivial⟩

theorem a41096 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41096 ⟨trivial, trivial, trivial⟩

theorem a41097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1027.g41097 ⟨trivial, trivial, a41096, trivial⟩

theorem a41098 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41098 ⟨trivial, trivial, trivial⟩

theorem a41099 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41099 ⟨trivial, trivial, trivial⟩

theorem a41100 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41100 ⟨trivial, a41099, trivial⟩

theorem a41101 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41101 ⟨trivial, a41100, trivial⟩

theorem a41102 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1027.g41102 ⟨trivial, trivial, trivial, trivial⟩

theorem a41103 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41103 ⟨trivial, a41102, trivial⟩

theorem a41104 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1027.g41104 ⟨trivial, a41103, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1027.g41105 ⟨a41104, a41101, a41098, trivial, trivial, a41097, trivial⟩

theorem a41106 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1027.g41106 ⟨a41105, trivial, trivial⟩

theorem a41107 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41107 ⟨trivial, a41106, trivial⟩

theorem a41108 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41108 ⟨trivial, trivial, trivial⟩

theorem a41109 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41109 ⟨trivial, a41108, trivial⟩

theorem a41110 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1027.g41110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41111 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1027.g41111 ⟨a41110, a41109, trivial, trivial⟩

theorem a41112 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1027.g41112 ⟨trivial, trivial, trivial⟩

theorem a41113 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41113 ⟨trivial, a41112, trivial⟩

theorem a41114 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1027.g41114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41115 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1027.g41115 ⟨a41114, a41113, trivial, trivial⟩

theorem a41116 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1027.g41116 ⟨trivial, a41115, trivial⟩

theorem a41117 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1027.g41117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41118 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1027.g41118 ⟨a41117, a41116, trivial, trivial, trivial, a41111, trivial⟩

theorem a41119 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1027.g41119 ⟨a41118, a41107, a41095, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
