module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0524
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0525
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0526
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0527
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0127
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0128
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0129
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0130

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20960 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20960 ⟨trivial, a20959, trivial⟩

theorem a20961 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0524.g20961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20962 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0524.g20962 ⟨a20961, trivial⟩

theorem a20963 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0524.g20963 ⟨a20962, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20964 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0524.g20964 ⟨a20963, a20960, trivial, a20949, trivial, trivial, trivial, trivial, a20945, trivial⟩

theorem a20965 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0524.g20965 ⟨a20964, a20937, a20900, a20897, trivial, trivial, trivial, a20890, trivial⟩

theorem a20966 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0524.g20966 ⟨a20965, a20865, a20722, trivial, trivial, a20717, trivial⟩

theorem a20967 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0524.g20967 ⟨a20966, a20639, a20476, trivial⟩

theorem a20968 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0524.g20968 ⟨trivial, trivial, trivial⟩

theorem a20969 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20969 ⟨trivial, a20968, trivial⟩

theorem a20970 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0524.g20970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20971 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0524.g20971 ⟨a20970, a20969, trivial, trivial⟩

theorem a20972 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0524.g20972 ⟨a20971, trivial, trivial⟩

theorem a20973 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0524.g20973 ⟨trivial, trivial, trivial, trivial⟩

theorem a20974 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20974 ⟨trivial, a20973, trivial⟩

theorem a20975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0524.g20975 ⟨trivial, a20974, trivial, trivial, trivial, trivial⟩

theorem a20976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0524.g20976 ⟨a20975, a20972, trivial⟩

theorem a20977 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0524.g20977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0524.g20978 ⟨a20977, trivial, trivial, trivial, trivial, trivial⟩

theorem a20979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0524.g20979 ⟨a20978, trivial, trivial⟩

theorem a20980 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0524.g20980 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0524.g20981 ⟨a20980, a20979, trivial⟩

theorem a20982 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20982 ⟨trivial, a20981, trivial⟩

theorem a20983 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0524.g20983 ⟨trivial, trivial, trivial, trivial⟩

theorem a20984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0524.g20984 ⟨trivial, trivial, trivial⟩

theorem a20985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20985 ⟨trivial, a20984, trivial⟩

theorem a20986 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0524.g20986 ⟨trivial, a20985, trivial, trivial⟩

theorem a20987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0524.g20987 ⟨trivial, trivial, trivial, trivial⟩

theorem a20988 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20988 ⟨trivial, a20987, trivial⟩

theorem a20989 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0524.g20989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20990 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0524.g20990 ⟨a20989, a20988, a20986, trivial⟩

theorem a20991 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20991 ⟨trivial, a20990, trivial⟩

theorem a20992 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0524.g20992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20993 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20993 ⟨trivial, a20992, trivial⟩

theorem a20994 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0524.g20994 ⟨trivial, a20993, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20995 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0524.g20995 ⟨a20994, a20991, trivial, trivial, trivial, a20983, trivial⟩

theorem a20996 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0524.g20996 ⟨a20995, a20982, a20976, trivial⟩

theorem a20997 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0524.g20997 ⟨trivial, trivial, trivial, trivial⟩

theorem a20998 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0524.g20998 ⟨trivial, a20997, trivial⟩

theorem a20999 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0524.g20999 ⟨a20998, a20996, trivial⟩

theorem a21000 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0525.g21000 ⟨a20999, a20967, trivial⟩

theorem a21001 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0525.g21001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21002 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0525.g21002 ⟨trivial, trivial, trivial, a21001, trivial⟩

theorem a21003 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21003 ⟨trivial, a21002, trivial⟩

theorem a21004 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0525.g21004 ⟨trivial, a21003, trivial, trivial, trivial, trivial, trivial⟩

theorem a21005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0525.g21005 ⟨a21004, trivial, trivial, trivial⟩

theorem a21006 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21006 ⟨trivial, a21005, trivial⟩

theorem a21007 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0525.g21007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21008 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0525.g21008 ⟨a21007, a21006, trivial⟩

theorem a21009 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21009 ⟨trivial, a21008, trivial⟩

theorem a21010 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0525.g21010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21011 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0525.g21011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21012 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0525.g21012 ⟨trivial, trivial, trivial⟩

theorem a21013 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0525.g21013 ⟨trivial, trivial, a21012, trivial⟩

theorem a21014 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21014 ⟨trivial, a21013, trivial⟩

theorem a21015 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0525.g21015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21016 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 19 Block0525.g21016 ⟨a21015, a21014, trivial, a21011, a21010, trivial, trivial, trivial⟩

theorem a21017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0525.g21017 ⟨a21016, a21009, trivial, trivial⟩

theorem a21018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0525.g21018 ⟨a21017, trivial, trivial⟩

theorem a21019 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0525.g21019 ⟨trivial, trivial, trivial, trivial⟩

theorem a21020 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21020 ⟨trivial, a21019, trivial⟩

theorem a21021 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0525.g21021 ⟨trivial, trivial, a21020, trivial⟩

theorem a21022 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0525.g21022 ⟨trivial, trivial, trivial, trivial⟩

theorem a21023 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21023 ⟨trivial, a21022, trivial⟩

theorem a21024 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0525.g21024 ⟨trivial, a21023, trivial, trivial, trivial, trivial, trivial⟩

theorem a21025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0525.g21025 ⟨a21024, trivial, trivial, trivial⟩

theorem a21026 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21026 ⟨trivial, a21025, trivial⟩

theorem a21027 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21027 ⟨trivial, a21026, trivial⟩

theorem a21028 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21028 ⟨trivial, a21027, trivial⟩

theorem a21029 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0525.g21029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21030 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0525.g21030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21031 ⟨trivial, a21030, trivial⟩

theorem a21032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0525.g21032 ⟨trivial, a21031, trivial, trivial⟩

theorem a21033 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21033 ⟨trivial, a21032, trivial⟩

theorem a21034 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21034 ⟨trivial, a21033, trivial⟩

theorem a21035 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0525.g21035 ⟨trivial, a21034, trivial⟩

theorem a21036 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0525.g21036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21037 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 190 Block0525.g21037 ⟨a21036, trivial, a21035, trivial, trivial, trivial, trivial, trivial, a21029, trivial⟩

theorem a21038 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0525.g21038 ⟨a21037, a21028, trivial, trivial, a21021, trivial⟩

theorem a21039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0525.g21039 ⟨a21038, trivial, trivial⟩

theorem a21040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21040 ⟨trivial, a21039, trivial⟩

theorem a21041 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0526.g21041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21042 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0526.g21042 ⟨a21041, trivial, trivial⟩

theorem a21043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0526.g21043 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0526.g21044 ⟨a21043, trivial, trivial, trivial⟩

theorem a21045 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21045 ⟨trivial, a21044, trivial⟩

theorem a21046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21046 ⟨trivial, a21045, trivial⟩

theorem a21047 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21047 ⟨trivial, a21046, trivial⟩

theorem a21048 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0526.g21048 ⟨trivial, trivial, trivial⟩

theorem a21049 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0526.g21049 ⟨trivial, a21048, trivial, trivial, trivial, trivial, trivial⟩

theorem a21050 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0526.g21050 ⟨a21049, a21047, trivial, trivial⟩

theorem a21051 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21051 ⟨trivial, a21050, trivial⟩

theorem a21052 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0526.g21052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21053 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21053 ⟨trivial, a21052, trivial⟩

theorem a21054 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0526.g21054 ⟨trivial, a21053, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21055 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0526.g21055 ⟨a21054, a21051, trivial, trivial, trivial, a21042, trivial⟩

theorem a21056 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0526.g21056 ⟨a21055, a21040, a21018, trivial⟩

theorem a21057 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0526.g21057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0526.g21058 ⟨a21057, trivial, trivial, trivial, trivial⟩

theorem a21059 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0526.g21059 ⟨a21058, trivial, trivial⟩

theorem a21060 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0526.g21060 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0526.g21061 ⟨a21060, a21059, trivial⟩

theorem a21062 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0526.g21062 ⟨trivial, trivial, a21061, trivial⟩

theorem a21063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0526.g21063 ⟨trivial, trivial, trivial, trivial⟩

theorem a21064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0526.g21064 ⟨trivial, trivial, a21063, trivial⟩

theorem a21065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0526.g21065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21066 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0526.g21066 ⟨a21065, a21064, trivial⟩

theorem a21067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21067 ⟨trivial, a21066, trivial⟩

theorem a21068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0526.g21068 ⟨trivial, trivial, trivial, trivial⟩

theorem a21069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21069 ⟨trivial, a21068, trivial⟩

theorem a21070 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21070 ⟨trivial, a21069, trivial⟩

theorem a21071 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21071 ⟨trivial, a21070, trivial⟩

theorem a21072 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0526.g21072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21073 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0526.g21073 ⟨trivial, trivial, trivial, a21072, trivial⟩

theorem a21074 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0526.g21074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21075 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0526.g21075 ⟨trivial, trivial, trivial⟩

theorem a21076 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0526.g21076 ⟨trivial, a21075, trivial, trivial⟩

theorem a21077 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21077 ⟨trivial, a21076, trivial⟩

theorem a21078 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0526.g21078 ⟨trivial, a21077, trivial⟩

theorem a21079 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0526.g21079 ⟨trivial, a21078, trivial, trivial⟩

theorem a21080 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21080 ⟨trivial, trivial, trivial⟩

theorem a21081 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21081 ⟨trivial, trivial, trivial⟩

theorem a21082 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0527.g21082 ⟨trivial, a21081, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21083 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 7 Block0527.g21083 ⟨a21082, a21080, a21079, a21074, a21073, trivial, trivial, trivial, trivial⟩

theorem a21084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0527.g21084 ⟨a21083, a21071, trivial, trivial, a21067, trivial⟩

theorem a21085 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0527.g21085 ⟨a21084, trivial, trivial⟩

theorem a21086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0527.g21086 ⟨trivial, trivial, trivial, trivial⟩

theorem a21087 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21087 ⟨trivial, trivial, trivial⟩

theorem a21088 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0527.g21088 ⟨a21087, trivial⟩

theorem a21089 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21089 ⟨trivial, trivial, trivial⟩

theorem a21090 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21090 ⟨trivial, a21089, trivial⟩

theorem a21091 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21091 ⟨trivial, a21090, trivial⟩

theorem a21092 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 447 Block0527.g21092 ⟨trivial, trivial, a21091, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21093 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0527.g21093 ⟨a21092, a21088, trivial, trivial, a21086, trivial⟩

theorem a21094 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0527.g21094 ⟨a21093, trivial, trivial⟩

theorem a21095 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21095 ⟨trivial, a21094, trivial⟩

theorem a21096 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21096 ⟨trivial, trivial, trivial⟩

theorem a21097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21097 ⟨trivial, a21096, trivial⟩

theorem a21098 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21098 ⟨trivial, a21097, trivial⟩

theorem a21099 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0527.g21099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21100 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0527.g21100 ⟨a21099, a21098, trivial, trivial⟩

theorem a21101 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0527.g21101 ⟨trivial, trivial, trivial, trivial⟩

theorem a21102 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21102 ⟨trivial, trivial, trivial⟩

theorem a21103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21103 ⟨trivial, a21102, trivial⟩

theorem a21104 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21104 ⟨trivial, a21103, trivial⟩

theorem a21105 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0527.g21105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21106 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0527.g21106 ⟨a21105, a21104, trivial, trivial⟩

theorem a21107 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21107 ⟨trivial, a21106, trivial⟩

theorem a21108 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0527.g21108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21109 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0527.g21109 ⟨a21108, a21107, a21101, trivial, trivial, a21100, trivial⟩

theorem a21110 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0527.g21110 ⟨a21109, a21095, a21085, trivial⟩

theorem a21111 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0527.g21111 ⟨trivial, trivial, trivial⟩

theorem a21112 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0527.g21112 ⟨a21111, a21110, trivial⟩

theorem a21113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0527.g21113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21114 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0527.g21114 ⟨a21113, trivial, trivial⟩

theorem a21115 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0527.g21115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0527.g21116 ⟨a21115, trivial, trivial⟩

theorem a21117 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0527.g21117 ⟨trivial, a21116, trivial⟩

theorem a21118 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0527.g21118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21119 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0527.g21119 ⟨a21118, a21117, trivial, a21114, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
