module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0524
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0525
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0526
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0527
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0130

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a20960 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0524.g20960 ⟨trivial, trivial, a20959, trivial⟩

theorem a20961 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20961 ⟨trivial, a20960, trivial⟩

theorem a20962 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0524.g20962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20963 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20963 ⟨trivial, a20962, trivial⟩

theorem a20964 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0524.g20964 ⟨trivial, a20963, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20965 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0524.g20965 ⟨a20964, a20961, trivial, trivial, trivial⟩

theorem a20966 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0524.g20966 ⟨a20965, a20957, trivial⟩

theorem a20967 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0524.g20967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20968 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0524.g20968 ⟨a20967, trivial, trivial, trivial⟩

theorem a20969 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0524.g20969 ⟨a20968, trivial⟩

theorem a20970 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0524.g20970 ⟨trivial, trivial, trivial⟩

theorem a20971 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0524.g20971 ⟨trivial, a20970, a20969, trivial⟩

theorem a20972 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0524.g20972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20973 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0524.g20973 ⟨a20972, a20971, trivial⟩

theorem a20974 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0524.g20974 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20975 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0524.g20975 ⟨a20974, trivial, trivial, trivial⟩

theorem a20976 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20976 ⟨trivial, a20975, trivial⟩

theorem a20977 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0524.g20977 ⟨trivial, trivial, a20976, trivial⟩

theorem a20978 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0524.g20978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20979 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0524.g20979 ⟨a20978, trivial, a20977, trivial⟩

theorem a20980 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20980 ⟨trivial, a20979, trivial⟩

theorem a20981 : GoodAt (mkPar 11 4) tab11 [0, 8, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0524.g20981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20982 : GoodAt (mkPar 11 4) tab11 [8, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20982 ⟨trivial, a20981, trivial⟩

theorem a20983 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 10 767 Block0524.g20983 ⟨trivial, a20982, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20984 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0524.g20984 ⟨a20983, a20980, trivial, trivial, a20973, trivial⟩

theorem a20985 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0524.g20985 ⟨a20984, a20966, trivial⟩

theorem a20986 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0524.g20986 ⟨trivial, trivial, trivial, trivial⟩

theorem a20987 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20987 ⟨trivial, a20986, trivial⟩

theorem a20988 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20988 ⟨trivial, a20987, trivial⟩

theorem a20989 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20989 ⟨trivial, a20988, trivial⟩

theorem a20990 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0524.g20990 ⟨trivial, a20989, trivial, trivial, trivial⟩

theorem a20991 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0524.g20991 ⟨a20990, trivial, trivial⟩

theorem a20992 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0524.g20992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20993 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0524.g20993 ⟨trivial, trivial, a20992, trivial⟩

theorem a20994 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20994 ⟨trivial, a20993, trivial⟩

theorem a20995 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0524.g20995 ⟨trivial, a20994, trivial, trivial, trivial, trivial, trivial⟩

theorem a20996 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0524.g20996 ⟨a20995, trivial, trivial, trivial⟩

theorem a20997 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0524.g20997 ⟨a20996, a20991, trivial⟩

theorem a20998 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0524.g20998 ⟨trivial, trivial, trivial, trivial⟩

theorem a20999 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0524.g20999 ⟨trivial, a20998, trivial⟩

theorem a21000 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0525.g21000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21001 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21001 ⟨trivial, a21000, trivial⟩

theorem a21002 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0525.g21002 ⟨trivial, a21001, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21003 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0525.g21003 ⟨a21002, a20999, trivial, trivial, trivial⟩

theorem a21004 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0525.g21004 ⟨a21003, a20997, trivial⟩

theorem a21005 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0525.g21005 ⟨trivial, trivial, trivial, trivial⟩

theorem a21006 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21006 ⟨trivial, a21005, trivial⟩

theorem a21007 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0525.g21007 ⟨trivial, a21006, trivial, trivial, trivial⟩

theorem a21008 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0525.g21008 ⟨a21007, trivial, trivial⟩

theorem a21009 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21009 ⟨trivial, a21008, trivial⟩

theorem a21010 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0525.g21010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21011 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0525.g21011 ⟨a21010, trivial, trivial, trivial, trivial⟩

theorem a21012 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0525.g21012 ⟨a21011, trivial, trivial⟩

theorem a21013 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 2, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0525.g21013 ⟨trivial, trivial, trivial, trivial⟩

theorem a21014 : GoodAt (mkPar 11 4) tab11 [5, 3, 2, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21014 ⟨trivial, a21013, trivial⟩

theorem a21015 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0525.g21015 ⟨trivial, a21014, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21016 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0525.g21016 ⟨a21015, trivial, trivial, trivial, trivial⟩

theorem a21017 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0525.g21017 ⟨a21016, a21012, a21009, trivial⟩

theorem a21018 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0525.g21018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21019 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0525.g21019 ⟨a21018, trivial, trivial, trivial, trivial⟩

theorem a21020 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0525.g21020 ⟨a21019, a21017, trivial⟩

theorem a21021 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21021 ⟨trivial, a21020, trivial⟩

theorem a21022 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0525.g21022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21023 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0525.g21023 ⟨a21022, trivial, trivial⟩

theorem a21024 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0525.g21024 ⟨a21023, trivial⟩

theorem a21025 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0525.g21025 ⟨trivial, trivial, trivial⟩

theorem a21026 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0525.g21026 ⟨trivial, a21025, a21024, trivial⟩

theorem a21027 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0525.g21027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21028 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0525.g21028 ⟨a21027, a21026, trivial⟩

theorem a21029 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0525.g21029 ⟨trivial, trivial, trivial, trivial⟩

theorem a21030 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0525.g21030 ⟨trivial, trivial, trivial, trivial⟩

theorem a21031 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21031 ⟨trivial, a21030, trivial⟩

theorem a21032 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0525.g21032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21033 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0525.g21033 ⟨a21032, a21031, a21029, trivial⟩

theorem a21034 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21034 ⟨trivial, a21033, trivial⟩

theorem a21035 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0525.g21035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21036 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0525.g21036 ⟨trivial, a21035, trivial⟩

theorem a21037 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 9 383 Block0525.g21037 ⟨trivial, a21036, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21038 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0525.g21038 ⟨a21037, a21034, trivial, trivial, a21028, trivial⟩

theorem a21039 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0525.g21039 ⟨a21038, a21021, a21004, trivial⟩

theorem a21040 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0526.g21040 ⟨trivial, trivial, trivial, trivial⟩

theorem a21041 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21041 ⟨trivial, a21040, trivial⟩

theorem a21042 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0526.g21042 ⟨a21041, a21039, trivial⟩

theorem a21043 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0526.g21043 ⟨trivial, trivial, trivial⟩

theorem a21044 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21044 ⟨trivial, a21043, trivial⟩

theorem a21045 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0526.g21045 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21046 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0526.g21046 ⟨a21045, a21044, trivial⟩

theorem a21047 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0526.g21047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21048 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0526.g21048 ⟨a21047, trivial, trivial, trivial⟩

theorem a21049 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21049 ⟨trivial, a21048, trivial⟩

theorem a21050 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0526.g21050 ⟨trivial, trivial, trivial⟩

theorem a21051 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0526.g21051 ⟨trivial, a21050, a21049, trivial⟩

theorem a21052 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0526.g21052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21053 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0526.g21053 ⟨a21052, a21051, trivial⟩

theorem a21054 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21054 ⟨trivial, a21053, trivial⟩

theorem a21055 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0526.g21055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21056 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0526.g21056 ⟨a21055, a21054, a21046, trivial⟩

theorem a21057 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0526.g21057 ⟨trivial, trivial, trivial, trivial⟩

theorem a21058 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21058 ⟨trivial, a21057, trivial⟩

theorem a21059 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0526.g21059 ⟨trivial, a21058, trivial, trivial⟩

theorem a21060 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0526.g21060 ⟨trivial, trivial, trivial⟩

theorem a21061 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0526.g21061 ⟨trivial, a21060, a21059, trivial⟩

theorem a21062 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0526.g21062 ⟨trivial, trivial, trivial⟩

theorem a21063 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0526.g21063 ⟨trivial, a21062, trivial, trivial⟩

theorem a21064 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21064 ⟨trivial, a21063, trivial⟩

theorem a21065 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0526.g21065 ⟨trivial, a21064, trivial, trivial⟩

theorem a21066 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0526.g21066 ⟨trivial, trivial, trivial, trivial⟩

theorem a21067 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0526.g21067 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21068 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0526.g21068 ⟨a21067, a21066, trivial⟩

theorem a21069 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0526.g21069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21070 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21070 ⟨trivial, a21069, trivial⟩

theorem a21071 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0526.g21071 ⟨trivial, a21070, trivial, trivial, trivial, trivial⟩

theorem a21072 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0526.g21072 ⟨a21071, a21068, trivial⟩

theorem a21073 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0526.g21073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21074 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0526.g21074 ⟨a21073, trivial, trivial, trivial, trivial⟩

theorem a21075 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0526.g21075 ⟨trivial, a21074, trivial⟩

theorem a21076 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0526.g21076 ⟨trivial, trivial, trivial, trivial⟩

theorem a21077 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0526.g21077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21078 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0526.g21078 ⟨a21077, a21076, a21075, trivial⟩

theorem a21079 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0526.g21079 ⟨trivial, trivial, trivial, trivial⟩

theorem a21080 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0527.g21080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21081 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21081 ⟨trivial, a21080, trivial⟩

theorem a21082 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0527.g21082 ⟨trivial, a21081, trivial, trivial, trivial, a21079, trivial⟩

theorem a21083 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0527.g21083 ⟨a21082, a21078, trivial⟩

theorem a21084 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21084 ⟨trivial, a21083, trivial⟩

theorem a21085 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21085 ⟨trivial, trivial, trivial, trivial⟩

theorem a21086 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21086 ⟨trivial, a21085, trivial⟩

theorem a21087 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21087 ⟨trivial, trivial, trivial, trivial⟩

theorem a21088 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0527.g21088 ⟨trivial, trivial, a21087, trivial⟩

theorem a21089 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21089 ⟨trivial, a21088, trivial⟩

theorem a21090 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0527.g21090 ⟨trivial, a21089, trivial, trivial, trivial, a21086, trivial⟩

theorem a21091 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0527.g21091 ⟨a21090, a21084, trivial, a21072, trivial⟩

theorem a21092 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21092 ⟨trivial, a21091, trivial⟩

theorem a21093 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0527.g21093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21094 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21094 ⟨trivial, a21093, trivial⟩

theorem a21095 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0527.g21095 ⟨trivial, trivial, a21094, trivial⟩

theorem a21096 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0527.g21096 ⟨trivial, trivial, a21095, trivial⟩

theorem a21097 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21097 ⟨trivial, a21096, trivial⟩

theorem a21098 : GoodAt (mkPar 11 4) tab11 [0, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0527.g21098 ⟨trivial, a21097, trivial, trivial, trivial⟩

theorem a21099 : GoodAt (mkPar 11 4) tab11 [0, 3, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21099 ⟨trivial, trivial, trivial, trivial⟩

theorem a21100 : GoodAt (mkPar 11 4) tab11 [3, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0527.g21100 ⟨trivial, trivial, a21099, trivial⟩

theorem a21101 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21101 ⟨trivial, trivial, trivial, trivial⟩

theorem a21102 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0527.g21102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21103 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0527.g21103 ⟨trivial, trivial, a21102, trivial⟩

theorem a21104 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21104 ⟨trivial, a21103, trivial⟩

theorem a21105 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0527.g21105 ⟨trivial, a21104, trivial, trivial, a21101, trivial⟩

theorem a21106 : GoodAt (mkPar 11 4) tab11 [6, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21106 ⟨trivial, a21105, trivial⟩

theorem a21107 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0527.g21107 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21108 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0527.g21108 ⟨a21107, trivial⟩

theorem a21109 : GoodAt (mkPar 11 4) tab11 [7, 7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0527.g21109 ⟨a21108, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21110 : GoodAt (mkPar 11 4) tab11 [7, 3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0527.g21110 ⟨a21109, a21106, trivial, trivial, a21100, trivial, trivial, a21098, trivial⟩

theorem a21111 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0527.g21111 ⟨a21110, a21092, trivial, a21065, a21061, trivial, trivial, a21056, trivial⟩

theorem a21112 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0527.g21112 ⟨a21111, a21042, trivial, a20985, trivial⟩

theorem a21113 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0527.g21113 ⟨a21112, a20951, trivial⟩

theorem a21114 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21114 ⟨trivial, trivial, trivial, trivial⟩

theorem a21115 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0527.g21115 ⟨a21114, trivial, trivial⟩

theorem a21116 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0527.g21116 ⟨trivial, trivial, trivial, trivial⟩

theorem a21117 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0527.g21117 ⟨a21116, a21115, trivial⟩

theorem a21118 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0527.g21118 ⟨trivial, a21117, trivial⟩

theorem a21119 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0527.g21119 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
