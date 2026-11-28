module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1424
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1425
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1426
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1427
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0355

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56960 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56960 ⟨trivial, a56959, trivial⟩

theorem a56961 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1424.g56961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56962 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1424.g56962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56961, trivial⟩

theorem a56963 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1424.g56963 ⟨a56962, a56960, trivial, a56958, trivial⟩

theorem a56964 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56964 ⟨trivial, a56963, trivial⟩

theorem a56965 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1424.g56965 ⟨trivial, trivial, trivial, trivial⟩

theorem a56966 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1424.g56966 ⟨a56965, a56964, trivial⟩

theorem a56967 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1424.g56967 ⟨trivial, trivial, trivial⟩

theorem a56968 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56968 ⟨trivial, a56967, trivial⟩

theorem a56969 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1424.g56969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56970 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1424.g56970 ⟨a56969, a56968, trivial, trivial, trivial, trivial⟩

theorem a56971 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1424.g56971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56972 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1424.g56972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56971, trivial⟩

theorem a56973 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1424.g56973 ⟨a56972, trivial, a56970, trivial⟩

theorem a56974 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56974 ⟨trivial, a56973, trivial⟩

theorem a56975 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1424.g56975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56976 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1424.g56976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56977 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56977 ⟨trivial, a56976, trivial⟩

theorem a56978 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1424.g56978 ⟨trivial, a56977, trivial, trivial, a56975, trivial⟩

theorem a56979 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1424.g56979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56980 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56980 ⟨trivial, a56979, trivial⟩

theorem a56981 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56981 ⟨trivial, a56980, trivial⟩

theorem a56982 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1424.g56982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56983 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1424.g56983 ⟨trivial, trivial, trivial, a56982, trivial⟩

theorem a56984 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56984 ⟨trivial, a56983, trivial⟩

theorem a56985 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1424.g56985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56986 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1424.g56986 ⟨a56985, a56984, a56981, trivial, trivial, trivial, trivial, a56978, trivial⟩

theorem a56987 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1424.g56987 ⟨a56986, a56974, a56966, trivial, trivial, trivial, a56956, trivial⟩

theorem a56988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1424.g56988 ⟨a56987, a56944, trivial, trivial⟩

theorem a56989 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1424.g56989 ⟨trivial, trivial, trivial, trivial⟩

theorem a56990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56990 ⟨trivial, a56989, trivial⟩

theorem a56991 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56991 ⟨trivial, a56990, trivial⟩

theorem a56992 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1424.g56992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56993 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1424.g56993 ⟨a56992, a56991, trivial, trivial⟩

theorem a56994 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56994 ⟨trivial, a56993, trivial⟩

theorem a56995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1424.g56995 ⟨a56994, a56988, trivial⟩

theorem a56996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1424.g56996 ⟨trivial, trivial, trivial, trivial⟩

theorem a56997 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1424.g56997 ⟨trivial, trivial, trivial, trivial⟩

theorem a56998 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1424.g56998 ⟨trivial, a56997, trivial⟩

theorem a56999 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1424.g56999 ⟨trivial, a56998, trivial, a56996, trivial⟩

theorem a57000 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1425.g57000 ⟨trivial, trivial, trivial, trivial⟩

theorem a57001 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57001 ⟨trivial, a57000, trivial⟩

theorem a57002 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1425.g57002 ⟨trivial, a57001, a56999, trivial⟩

theorem a57003 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1425.g57003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57004 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1425.g57004 ⟨trivial, trivial, trivial, a57003, trivial⟩

theorem a57005 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1425.g57005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57006 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1425.g57006 ⟨trivial, trivial, a57005, trivial⟩

theorem a57007 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1425.g57007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57008 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1425.g57008 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57009 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1425.g57009 ⟨trivial, trivial, a57008, trivial⟩

theorem a57010 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57010 ⟨trivial, a57009, trivial⟩

theorem a57011 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1425.g57011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57012 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1425.g57012 ⟨a57011, a57010, a57007, a57006, trivial, trivial, trivial, a57004, trivial⟩

theorem a57013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1425.g57013 ⟨a57012, a57002, trivial, trivial⟩

theorem a57014 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1425.g57014 ⟨trivial, trivial, trivial⟩

theorem a57015 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1425.g57015 ⟨trivial, trivial, trivial, trivial⟩

theorem a57016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1425.g57016 ⟨trivial, trivial, a57015, trivial⟩

theorem a57017 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1425.g57017 ⟨trivial, trivial, trivial, trivial⟩

theorem a57018 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57018 ⟨trivial, a57017, trivial⟩

theorem a57019 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1425.g57019 ⟨trivial, a57018, a57016, trivial⟩

theorem a57020 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1425.g57020 ⟨trivial, trivial, trivial⟩

theorem a57021 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1425.g57021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57020, trivial⟩

theorem a57022 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1425.g57022 ⟨a57021, trivial, trivial, trivial, trivial⟩

theorem a57023 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1425.g57023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57024 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1425.g57024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57023, trivial⟩

theorem a57025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1425.g57025 ⟨a57024, trivial, a57022, trivial⟩

theorem a57026 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57026 ⟨trivial, a57025, trivial⟩

theorem a57027 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1425.g57027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57028 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1425.g57028 ⟨trivial, trivial, trivial, a57027, trivial⟩

theorem a57029 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1425.g57029 ⟨trivial, trivial, trivial, trivial⟩

theorem a57030 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1425.g57030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57031 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1425.g57031 ⟨trivial, trivial, trivial, a57030, trivial⟩

theorem a57032 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57032 ⟨trivial, a57031, trivial⟩

theorem a57033 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1425.g57033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57034 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1425.g57034 ⟨a57033, a57032, trivial, a57029, trivial, trivial, trivial, a57028, trivial⟩

theorem a57035 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1425.g57035 ⟨a57034, a57026, a57019, trivial, trivial⟩

theorem a57036 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57036 ⟨trivial, a57035, trivial⟩

theorem a57037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1425.g57037 ⟨trivial, trivial, trivial, trivial⟩

theorem a57038 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1425.g57038 ⟨trivial, a57037, trivial⟩

theorem a57039 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1425.g57039 ⟨trivial, a57038, trivial, trivial, trivial⟩

theorem a57040 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57041 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57041 ⟨trivial, a57040, trivial⟩

theorem a57042 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1426.g57042 ⟨trivial, a57041, trivial, trivial, trivial, trivial⟩

theorem a57043 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57043 ⟨trivial, a57042, trivial⟩

theorem a57044 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1426.g57044 ⟨trivial, a57043, trivial, trivial, trivial, trivial, trivial, a57039, trivial⟩

theorem a57045 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1426.g57045 ⟨a57044, a57036, a57014, trivial, trivial, a57013, trivial⟩

theorem a57046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1426.g57046 ⟨a57045, a56995, trivial, trivial⟩

theorem a57047 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1426.g57047 ⟨trivial, trivial, trivial⟩

theorem a57048 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1426.g57048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57049 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1426.g57049 ⟨a57048, a57047, trivial, trivial⟩

theorem a57050 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57050 ⟨trivial, a57049, trivial⟩

theorem a57051 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1426.g57051 ⟨trivial, a57050, trivial, trivial⟩

theorem a57052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57053 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57053 ⟨trivial, a57052, trivial⟩

theorem a57054 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57055 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1426.g57055 ⟨trivial, trivial, trivial, a57054, trivial⟩

theorem a57056 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1426.g57056 ⟨trivial, trivial, trivial⟩

theorem a57057 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57058 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1426.g57058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57059 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 78 Block1426.g57059 ⟨a57058, trivial, a57057, a57056, trivial, trivial, trivial, a57055, trivial⟩

theorem a57060 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1426.g57060 ⟨a57059, a57053, trivial, trivial⟩

theorem a57061 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57061 ⟨trivial, a57060, trivial⟩

theorem a57062 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57063 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57063 ⟨trivial, a57062, trivial⟩

theorem a57064 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1426.g57064 ⟨trivial, a57063, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1426.g57065 ⟨a57064, a57061, a57051, trivial, trivial⟩

theorem a57066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1426.g57066 ⟨trivial, trivial, trivial, trivial⟩

theorem a57067 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57067 ⟨trivial, a57066, trivial⟩

theorem a57068 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57069 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1426.g57069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a57068, trivial⟩

theorem a57070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 5 Block1426.g57070 ⟨a57069, trivial, a57067, trivial, trivial⟩

theorem a57071 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57071 ⟨trivial, a57070, trivial⟩

theorem a57072 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1426.g57072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57073 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57073 ⟨trivial, a57072, trivial⟩

theorem a57074 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1426.g57074 ⟨trivial, a57073, trivial, trivial, trivial, trivial, trivial⟩

theorem a57075 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1426.g57075 ⟨a57074, a57071, trivial, trivial, trivial⟩

theorem a57076 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57076 ⟨trivial, a57075, trivial⟩

theorem a57077 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1426.g57077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57078 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1426.g57078 ⟨trivial, a57077, trivial⟩

theorem a57079 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1426.g57079 ⟨trivial, a57078, trivial, trivial, trivial, trivial⟩

theorem a57080 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1427.g57080 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57081 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57081 ⟨trivial, a57080, trivial⟩

theorem a57082 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1427.g57082 ⟨trivial, a57081, trivial, trivial, trivial, trivial⟩

theorem a57083 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57083 ⟨trivial, a57082, trivial⟩

theorem a57084 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1427.g57084 ⟨trivial, a57083, trivial, trivial, trivial, trivial, a57079, trivial⟩

theorem a57085 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1427.g57085 ⟨a57084, a57076, trivial, trivial, a57065, trivial⟩

theorem a57086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1427.g57086 ⟨a57085, a57046, trivial⟩

theorem a57087 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1427.g57087 ⟨a57086, trivial⟩

theorem a57088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1427.g57088 ⟨a57087, a56923, trivial⟩

theorem a57089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1427.g57089 ⟨a57088, trivial⟩

theorem a57090 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1427.g57090 ⟨a57089, trivial⟩

theorem a57091 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1427.g57091 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1427.g57092 ⟨a57091, trivial, trivial⟩

theorem a57093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1427.g57093 ⟨trivial, trivial, trivial, trivial, a57092, trivial⟩

theorem a57094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1427.g57094 ⟨a57093, trivial, trivial⟩

theorem a57095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1427.g57095 ⟨trivial, trivial, a57094, trivial⟩

theorem a57096 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1427.g57096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57097 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1427.g57097 ⟨a57096, trivial, trivial⟩

theorem a57098 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1427.g57098 ⟨trivial, trivial, a57097, trivial⟩

theorem a57099 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1427.g57099 ⟨trivial, trivial, trivial, trivial⟩

theorem a57100 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57100 ⟨trivial, a57099, trivial⟩

theorem a57101 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57101 ⟨trivial, a57100, trivial⟩

theorem a57102 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1427.g57102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57103 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1427.g57103 ⟨a57102, a57101, trivial, trivial, trivial, a57098, trivial⟩

theorem a57104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1427.g57104 ⟨a57103, trivial, trivial⟩

theorem a57105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57105 ⟨trivial, a57104, trivial⟩

theorem a57106 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1427.g57106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57107 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1427.g57107 ⟨a57106, trivial, trivial⟩

theorem a57108 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1427.g57108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57109 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1427.g57109 ⟨a57108, trivial, trivial, trivial⟩

theorem a57110 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57110 ⟨trivial, a57109, trivial⟩

theorem a57111 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1427.g57111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57112 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1427.g57112 ⟨a57111, a57110, trivial, trivial, trivial, a57107, trivial⟩

theorem a57113 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1427.g57113 ⟨a57112, a57105, trivial, trivial⟩

theorem a57114 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1427.g57114 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57115 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1427.g57115 ⟨trivial, trivial, trivial, trivial, a57114, trivial⟩

theorem a57116 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1427.g57116 ⟨a57115, a57113, trivial⟩

theorem a57117 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1427.g57117 ⟨trivial, a57116, trivial⟩

theorem a57118 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1427.g57118 ⟨trivial, trivial, trivial, trivial⟩

theorem a57119 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1427.g57119 ⟨trivial, trivial, trivial, a57118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
