module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0324
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0325
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0326
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0327
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0080

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a12960 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0324.g12960 ⟨a12959, trivial, trivial, trivial⟩

theorem a12961 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0324.g12961 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12962 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12962 ⟨trivial, a12961, trivial⟩

theorem a12963 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12963 ⟨trivial, a12962, trivial⟩

theorem a12964 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0324.g12964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12965 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0324.g12965 ⟨a12964, trivial, trivial, trivial, trivial⟩

theorem a12966 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12966 ⟨trivial, a12965, trivial⟩

theorem a12967 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0324.g12967 ⟨trivial, trivial, trivial⟩

theorem a12968 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0324.g12968 ⟨trivial, a12967, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12969 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0324.g12969 ⟨a12968, a12966, a12963, trivial, trivial, a12960, trivial⟩

theorem a12970 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0324.g12970 ⟨a12969, a12958, trivial, trivial⟩

theorem a12971 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12971 ⟨trivial, a12970, trivial⟩

theorem a12972 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12972 ⟨trivial, trivial, trivial, trivial⟩

theorem a12973 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0324.g12973 ⟨a12972, a12971, trivial⟩

theorem a12974 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12974 ⟨trivial, trivial, trivial, trivial⟩

theorem a12975 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0324.g12975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12976 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12976 ⟨trivial, trivial, trivial, trivial⟩

theorem a12977 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0324.g12977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12978 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12978 ⟨trivial, a12977, trivial⟩

theorem a12979 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0324.g12979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12980 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0324.g12980 ⟨a12979, a12978, trivial, trivial, trivial, trivial, trivial, a12976, trivial⟩

theorem a12981 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0324.g12981 ⟨a12980, a12975, a12974, trivial, trivial⟩

theorem a12982 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12982 ⟨trivial, trivial, trivial, trivial⟩

theorem a12983 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0324.g12983 ⟨trivial, trivial, trivial⟩

theorem a12984 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12984 ⟨trivial, a12983, trivial⟩

theorem a12985 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0324.g12985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12986 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0324.g12986 ⟨a12985, a12984, trivial, trivial, trivial⟩

theorem a12987 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0324.g12987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12988 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0324.g12988 ⟨a12987, trivial, trivial, trivial⟩

theorem a12989 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12989 ⟨trivial, a12988, trivial⟩

theorem a12990 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12990 ⟨trivial, trivial, trivial, trivial⟩

theorem a12991 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0324.g12991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12992 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12992 ⟨trivial, a12991, trivial⟩

theorem a12993 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0324.g12993 ⟨trivial, a12992, trivial, trivial, trivial, trivial, a12990, trivial⟩

theorem a12994 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0324.g12994 ⟨a12993, a12989, trivial, trivial, trivial, trivial⟩

theorem a12995 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0324.g12995 ⟨trivial, a12994, trivial⟩

theorem a12996 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0324.g12996 ⟨trivial, a12995, a12986, trivial⟩

theorem a12997 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0324.g12997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12998 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0324.g12998 ⟨trivial, trivial, trivial, trivial⟩

theorem a12999 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0324.g12999 ⟨trivial, trivial, a12998, trivial⟩

theorem a13000 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0325.g13000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13001 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0325.g13001 ⟨a13000, trivial, a12999, trivial⟩

theorem a13002 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13002 ⟨trivial, a13001, trivial⟩

theorem a13003 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0325.g13003 ⟨trivial, trivial, trivial, trivial⟩

theorem a13004 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0325.g13004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13005 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13005 ⟨trivial, a13004, trivial⟩

theorem a13006 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0325.g13006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13007 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0325.g13007 ⟨a13006, a13005, trivial, trivial, trivial, trivial, trivial, a13003, trivial⟩

theorem a13008 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0325.g13008 ⟨a13007, a13002, a12997, trivial, trivial, trivial⟩

theorem a13009 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13009 ⟨trivial, a13008, trivial⟩

theorem a13010 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0325.g13010 ⟨trivial, trivial, trivial, trivial⟩

theorem a13011 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13011 ⟨trivial, a13010, trivial⟩

theorem a13012 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0325.g13012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13013 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0325.g13013 ⟨a13012, a13011, trivial, trivial, trivial, trivial⟩

theorem a13014 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0325.g13014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13015 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13015 ⟨trivial, a13014, trivial⟩

theorem a13016 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0325.g13016 ⟨trivial, a13015, trivial, trivial, trivial, trivial, trivial⟩

theorem a13017 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13017 ⟨trivial, a13016, trivial⟩

theorem a13018 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0325.g13018 ⟨trivial, a13017, trivial, trivial⟩

theorem a13019 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0325.g13019 ⟨trivial, trivial, trivial, trivial⟩

theorem a13020 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13020 ⟨trivial, a13019, trivial⟩

theorem a13021 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0325.g13021 ⟨trivial, a13020, trivial, trivial, trivial, trivial, trivial⟩

theorem a13022 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13022 ⟨trivial, a13021, trivial⟩

theorem a13023 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0325.g13023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13024 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0325.g13024 ⟨a13023, a13022, a13018, trivial, trivial, trivial, trivial, a13013, trivial⟩

theorem a13025 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0325.g13025 ⟨a13024, a13009, a12996, a12982, trivial, a12981, trivial⟩

theorem a13026 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0325.g13026 ⟨a13025, a12973, a12952, trivial⟩

theorem a13027 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0325.g13027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13028 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0325.g13028 ⟨a13027, trivial, trivial, trivial, trivial⟩

theorem a13029 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0325.g13029 ⟨trivial, trivial, trivial⟩

theorem a13030 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0325.g13030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13031 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0325.g13031 ⟨a13030, a13029, a13028, trivial⟩

theorem a13032 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13032 ⟨trivial, a13031, trivial⟩

theorem a13033 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0325.g13033 ⟨a13032, a13026, trivial⟩

theorem a13034 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0325.g13034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13035 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0325.g13035 ⟨trivial, trivial, trivial, a13034, trivial⟩

theorem a13036 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0325.g13036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13037 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0325.g13037 ⟨trivial, a13036, trivial⟩

theorem a13038 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0325.g13038 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13039 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0325.g13039 ⟨trivial, trivial, trivial, trivial⟩

theorem a13040 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13040 ⟨trivial, a13039, trivial⟩

theorem a13041 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0326.g13041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13042 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 23 Block0326.g13042 ⟨a13041, a13040, trivial, a13038, trivial, trivial, trivial, trivial⟩

theorem a13043 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0326.g13043 ⟨a13042, a13037, a13035, trivial, trivial⟩

theorem a13044 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0326.g13044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13045 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0326.g13045 ⟨trivial, trivial, a13044, trivial⟩

theorem a13046 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0326.g13046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13047 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0326.g13047 ⟨a13046, trivial, trivial, trivial, trivial⟩

theorem a13048 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0326.g13048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13049 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0326.g13049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13050 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13050 ⟨trivial, trivial, trivial, trivial⟩

theorem a13051 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13051 ⟨trivial, a13050, trivial⟩

theorem a13052 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0326.g13052 ⟨trivial, a13051, trivial, trivial, trivial, trivial⟩

theorem a13053 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13053 ⟨trivial, a13052, trivial⟩

theorem a13054 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0326.g13054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13055 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0326.g13055 ⟨a13054, a13053, a13049, a13048, trivial, trivial, a13047, trivial⟩

theorem a13056 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0326.g13056 ⟨a13055, a13045, a13043, trivial⟩

theorem a13057 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13057 ⟨trivial, trivial, trivial, trivial⟩

theorem a13058 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13058 ⟨trivial, trivial, trivial, trivial⟩

theorem a13059 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13059 ⟨trivial, trivial, trivial, trivial⟩

theorem a13060 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13060 ⟨trivial, a13059, trivial⟩

theorem a13061 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0326.g13061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13062 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0326.g13062 ⟨a13061, a13060, a13058, trivial⟩

theorem a13063 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0326.g13063 ⟨trivial, trivial, a13062, trivial⟩

theorem a13064 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0326.g13064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13065 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13065 ⟨trivial, trivial, trivial, trivial⟩

theorem a13066 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13066 ⟨trivial, trivial, trivial, trivial⟩

theorem a13067 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13067 ⟨trivial, a13066, trivial⟩

theorem a13068 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0326.g13068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13069 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0326.g13069 ⟨a13068, a13067, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13070 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0326.g13070 ⟨a13069, a13065, a13064, trivial, trivial⟩

theorem a13071 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13071 ⟨trivial, trivial, trivial, trivial⟩

theorem a13072 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13072 ⟨trivial, trivial, trivial, trivial⟩

theorem a13073 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0326.g13073 ⟨trivial, trivial, trivial⟩

theorem a13074 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0326.g13074 ⟨trivial, trivial, a13073, trivial, trivial⟩

theorem a13075 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13075 ⟨trivial, trivial, trivial, trivial⟩

theorem a13076 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0326.g13076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13077 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0326.g13077 ⟨trivial, trivial, trivial, trivial⟩

theorem a13078 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0326.g13078 ⟨trivial, a13077, trivial⟩

theorem a13079 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0326.g13079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13080 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0327.g13080 ⟨a13079, a13078, trivial, a13076, trivial, trivial, trivial, a13075, trivial⟩

theorem a13081 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0327.g13081 ⟨a13080, a13074, a13072, trivial, trivial⟩

theorem a13082 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13082 ⟨trivial, a13081, trivial⟩

theorem a13083 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0327.g13083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13084 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0327.g13084 ⟨a13083, trivial, trivial, trivial, trivial⟩

theorem a13085 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13086 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0327.g13086 ⟨trivial, trivial, trivial, trivial⟩

theorem a13087 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13087 ⟨trivial, a13086, trivial⟩

theorem a13088 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0327.g13088 ⟨trivial, a13087, trivial, trivial, trivial, trivial⟩

theorem a13089 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13089 ⟨trivial, a13088, trivial⟩

theorem a13090 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0327.g13090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13091 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0327.g13091 ⟨a13090, a13089, trivial, a13085, trivial, trivial, a13084, trivial⟩

theorem a13092 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0327.g13092 ⟨a13091, a13082, a13071, a13070, trivial⟩

theorem a13093 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13094 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13094 ⟨trivial, a13093, trivial⟩

theorem a13095 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0327.g13095 ⟨a13094, a13092, trivial⟩

theorem a13096 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13097 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13098 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13098 ⟨trivial, a13097, trivial⟩

theorem a13099 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0327.g13099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13100 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0327.g13100 ⟨a13099, a13098, trivial, a13096, trivial⟩

theorem a13101 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13102 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0327.g13102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13103 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0327.g13103 ⟨trivial, trivial, a13102, trivial⟩

theorem a13104 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0327.g13104 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13105 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0327.g13105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13106 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0327.g13106 ⟨a13105, trivial, trivial, trivial, trivial, trivial⟩

theorem a13107 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13107 ⟨trivial, a13106, trivial⟩

theorem a13108 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0327.g13108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13109 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0327.g13109 ⟨a13108, a13107, trivial, trivial, a13104, trivial⟩

theorem a13110 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0327.g13110 ⟨trivial, a13109, trivial⟩

theorem a13111 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0327.g13111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13112 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0327.g13112 ⟨a13111, a13110, a13103, a13101, trivial, trivial, trivial, a13100, trivial⟩

theorem a13113 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0327.g13113 ⟨a13112, a13095, a13063, a13057, trivial, a13056, trivial⟩

theorem a13114 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0327.g13114 ⟨a13113, a13033, a12905, a12893, trivial⟩

theorem a13115 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0327.g13115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13116 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0327.g13116 ⟨a13115, trivial, trivial, trivial⟩

theorem a13117 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0327.g13117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13118 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0327.g13118 ⟨a13117, trivial, a13116, trivial⟩

theorem a13119 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0327.g13119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
