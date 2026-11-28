module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0324
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0325
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0326
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0327
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0073
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0075
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0077
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0078
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0079
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0080

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a12960 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0324.g12960 ⟨a12959, a12955, trivial, trivial, a12939, trivial⟩

theorem a12961 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0324.g12961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12962 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12962 ⟨trivial, a12961, trivial⟩

theorem a12963 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0324.g12963 ⟨a12962, a12960, trivial⟩

theorem a12964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0324.g12964 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0324.g12965 ⟨trivial, trivial, a12964, trivial⟩

theorem a12966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12966 ⟨trivial, a12965, trivial⟩

theorem a12967 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12967 ⟨trivial, a12966, trivial⟩

theorem a12968 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0324.g12968 ⟨trivial, trivial, a12967, trivial⟩

theorem a12969 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12969 ⟨trivial, a12968, trivial⟩

theorem a12970 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0324.g12970 ⟨trivial, a12969, trivial, trivial, trivial, trivial⟩

theorem a12971 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0324.g12971 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12972 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12972 ⟨trivial, a12971, trivial⟩

theorem a12973 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0324.g12973 ⟨trivial, a12972, trivial, trivial, trivial, a12970, trivial⟩

theorem a12974 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0324.g12974 ⟨trivial, trivial, trivial, trivial⟩

theorem a12975 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12975 ⟨trivial, a12974, trivial⟩

theorem a12976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0324.g12976 ⟨trivial, a12975, trivial, trivial, trivial, trivial⟩

theorem a12977 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0324.g12977 ⟨trivial, trivial, trivial, trivial⟩

theorem a12978 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12978 ⟨trivial, a12977, trivial⟩

theorem a12979 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0324.g12979 ⟨trivial, a12978, trivial, trivial, trivial, trivial⟩

theorem a12980 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12980 ⟨trivial, a12979, trivial⟩

theorem a12981 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0324.g12981 ⟨trivial, a12980, trivial, a12976, trivial⟩

theorem a12982 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0324.g12982 ⟨a12981, trivial⟩

theorem a12983 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0324.g12983 ⟨trivial, a12982, trivial, trivial⟩

theorem a12984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0324.g12984 ⟨trivial, trivial, trivial⟩

theorem a12985 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12985 ⟨trivial, a12984, trivial⟩

theorem a12986 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0324.g12986 ⟨trivial, trivial, a12985, trivial⟩

theorem a12987 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12987 ⟨trivial, a12986, trivial⟩

theorem a12988 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0324.g12988 ⟨trivial, a12987, trivial, trivial, trivial, trivial⟩

theorem a12989 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0324.g12989 ⟨trivial, trivial, trivial, trivial⟩

theorem a12990 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0324.g12990 ⟨trivial, trivial, trivial, trivial⟩

theorem a12991 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12991 ⟨trivial, a12990, trivial⟩

theorem a12992 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0324.g12992 ⟨trivial, a12991, a12989, trivial, trivial, trivial⟩

theorem a12993 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12993 ⟨trivial, a12992, trivial⟩

theorem a12994 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0324.g12994 ⟨trivial, a12993, trivial, trivial, trivial, a12988, trivial⟩

theorem a12995 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0324.g12995 ⟨trivial, a12994, trivial⟩

theorem a12996 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0324.g12996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12997 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0324.g12997 ⟨a12996, trivial⟩

theorem a12998 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0324.g12998 ⟨a12997, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12999 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0324.g12999 ⟨a12998, a12995, trivial, a12983, trivial, trivial, trivial, trivial, a12973, trivial⟩

theorem a13000 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0325.g13000 ⟨a12999, a12963, trivial, a12920, a12902, trivial, trivial, trivial, a12894, trivial⟩

theorem a13001 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0325.g13001 ⟨a13000, a12854, trivial, a12716, trivial, trivial, trivial, a12683, trivial⟩

theorem a13002 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0325.g13002 ⟨a13001, a12552, trivial, trivial, trivial, a12320, trivial⟩

theorem a13003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0325.g13003 ⟨a13002, a12072, a11813, trivial⟩

theorem a13004 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0325.g13004 ⟨trivial, trivial, trivial⟩

theorem a13005 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0325.g13005 ⟨trivial, trivial, trivial, a13004, trivial⟩

theorem a13006 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0325.g13006 ⟨a13005, trivial, trivial⟩

theorem a13007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0325.g13007 ⟨trivial, trivial, trivial, trivial⟩

theorem a13008 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0325.g13008 ⟨a13007, trivial⟩

theorem a13009 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0325.g13009 ⟨trivial, a13008, trivial, trivial⟩

theorem a13010 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0325.g13010 ⟨a13009, trivial⟩

theorem a13011 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0325.g13011 ⟨a13010, trivial⟩

theorem a13012 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13012 ⟨trivial, a13011, trivial⟩

theorem a13013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0325.g13013 ⟨trivial, trivial, trivial⟩

theorem a13014 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0325.g13014 ⟨trivial, trivial, trivial, trivial, a13013, trivial⟩

theorem a13015 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0325.g13015 ⟨a13014, trivial, trivial, trivial⟩

theorem a13016 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0325.g13016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0325.g13017 ⟨a13016, trivial, trivial, trivial, trivial⟩

theorem a13018 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0325.g13018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13019 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13019 ⟨trivial, a13018, trivial⟩

theorem a13020 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0325.g13020 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13021 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0325.g13021 ⟨trivial, trivial, trivial, trivial, trivial, a13020, trivial⟩

theorem a13022 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0325.g13022 ⟨a13021, a13019, trivial, trivial, a13017, trivial⟩

theorem a13023 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0325.g13023 ⟨a13022, a13015, trivial⟩

theorem a13024 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13024 ⟨trivial, a13023, trivial⟩

theorem a13025 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0325.g13025 ⟨trivial, trivial, trivial, trivial⟩

theorem a13026 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13026 ⟨trivial, a13025, trivial⟩

theorem a13027 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0325.g13027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13028 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0325.g13028 ⟨a13027, a13026, trivial, trivial⟩

theorem a13029 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0325.g13029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13030 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0325.g13030 ⟨a13029, a13028, trivial⟩

theorem a13031 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0325.g13031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0325.g13032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13033 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13033 ⟨trivial, a13032, trivial⟩

theorem a13034 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0325.g13034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13035 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0325.g13035 ⟨trivial, trivial, trivial, trivial, trivial, a13034, trivial⟩

theorem a13036 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0325.g13036 ⟨a13035, a13033, a13031, trivial⟩

theorem a13037 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0325.g13037 ⟨trivial, a13036, trivial⟩

theorem a13038 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0325.g13038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13039 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0325.g13039 ⟨trivial, trivial, a13038, trivial⟩

theorem a13040 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0326.g13040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13041 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0326.g13041 ⟨a13040, trivial⟩

theorem a13042 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0326.g13042 ⟨trivial, a13041, trivial, trivial, trivial, a13039, trivial⟩

theorem a13043 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0326.g13043 ⟨a13042, a13037, trivial, trivial, trivial, a13030, trivial⟩

theorem a13044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0326.g13044 ⟨a13043, a13024, trivial, trivial, trivial⟩

theorem a13045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0326.g13045 ⟨a13044, trivial, trivial⟩

theorem a13046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0326.g13046 ⟨trivial, trivial, trivial⟩

theorem a13047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0326.g13047 ⟨trivial, trivial, a13046, trivial⟩

theorem a13048 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0326.g13048 ⟨trivial, trivial, trivial, trivial⟩

theorem a13049 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0326.g13049 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13050 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0326.g13050 ⟨a13049, a13048, trivial⟩

theorem a13051 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13051 ⟨trivial, a13050, trivial⟩

theorem a13052 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0326.g13052 ⟨trivial, trivial, trivial, trivial⟩

theorem a13053 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13053 ⟨trivial, a13052, trivial⟩

theorem a13054 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0326.g13054 ⟨trivial, a13053, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13055 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0326.g13055 ⟨a13054, a13051, trivial, trivial, trivial, a13047, trivial⟩

theorem a13056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0326.g13056 ⟨a13055, trivial, trivial⟩

theorem a13057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0326.g13057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0326.g13058 ⟨a13057, trivial, trivial⟩

theorem a13059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13059 ⟨trivial, a13058, trivial⟩

theorem a13060 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13060 ⟨trivial, a13059, trivial⟩

theorem a13061 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0326.g13061 ⟨trivial, trivial, trivial, trivial⟩

theorem a13062 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13062 ⟨trivial, a13061, trivial⟩

theorem a13063 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0326.g13063 ⟨trivial, a13062, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13064 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0326.g13064 ⟨a13063, a13060, trivial, trivial⟩

theorem a13065 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0326.g13065 ⟨trivial, trivial, trivial, trivial⟩

theorem a13066 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0326.g13066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0326.g13067 ⟨a13066, trivial, a13065, trivial⟩

theorem a13068 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13068 ⟨trivial, a13067, trivial⟩

theorem a13069 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0326.g13069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13070 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0326.g13070 ⟨a13069, a13068, trivial, trivial, trivial⟩

theorem a13071 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13071 ⟨trivial, a13070, trivial⟩

theorem a13072 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0326.g13072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13073 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0326.g13073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13074 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13074 ⟨trivial, a13073, trivial⟩

theorem a13075 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0326.g13075 ⟨trivial, a13074, trivial, trivial, trivial, trivial⟩

theorem a13076 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0326.g13076 ⟨trivial, a13075, trivial⟩

theorem a13077 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0326.g13077 ⟨trivial, a13076, trivial, trivial, trivial, trivial, a13072, trivial⟩

theorem a13078 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0326.g13078 ⟨a13077, a13071, trivial, trivial, trivial, a13064, trivial⟩

theorem a13079 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0326.g13079 ⟨a13078, trivial, trivial, a13056, trivial⟩

theorem a13080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0327.g13080 ⟨a13079, a13045, trivial⟩

theorem a13081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0327.g13081 ⟨trivial, trivial, trivial⟩

theorem a13082 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13082 ⟨trivial, a13081, trivial⟩

theorem a13083 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0327.g13083 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0327.g13084 ⟨a13083, a13082, trivial⟩

theorem a13085 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0327.g13085 ⟨trivial, trivial, trivial, trivial⟩

theorem a13086 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0327.g13086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13087 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0327.g13087 ⟨a13086, trivial, trivial⟩

theorem a13088 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0327.g13088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13089 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0327.g13089 ⟨a13088, a13087, trivial⟩

theorem a13090 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13090 ⟨trivial, a13089, trivial⟩

theorem a13091 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0327.g13091 ⟨trivial, trivial, trivial, trivial⟩

theorem a13092 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0327.g13092 ⟨trivial, trivial, trivial, trivial⟩

theorem a13093 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13093 ⟨trivial, a13092, trivial⟩

theorem a13094 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0327.g13094 ⟨trivial, a13093, trivial, trivial, trivial, trivial, trivial, a13091, trivial⟩

theorem a13095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0327.g13095 ⟨a13094, a13090, a13085, trivial, trivial, a13084, trivial⟩

theorem a13096 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0327.g13096 ⟨a13095, trivial, trivial⟩

theorem a13097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0327.g13097 ⟨trivial, trivial, trivial, trivial⟩

theorem a13098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0327.g13098 ⟨trivial, trivial, trivial⟩

theorem a13099 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13099 ⟨trivial, a13098, trivial⟩

theorem a13100 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13100 ⟨trivial, a13099, trivial⟩

theorem a13101 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0327.g13101 ⟨trivial, trivial, trivial⟩

theorem a13102 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0327.g13102 ⟨trivial, a13101, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13103 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0327.g13103 ⟨a13102, a13100, trivial, trivial, trivial, a13097, trivial⟩

theorem a13104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0327.g13104 ⟨a13103, trivial, trivial⟩

theorem a13105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13105 ⟨trivial, a13104, trivial⟩

theorem a13106 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0327.g13106 ⟨trivial, trivial, trivial⟩

theorem a13107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13107 ⟨trivial, a13106, trivial⟩

theorem a13108 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13108 ⟨trivial, a13107, trivial⟩

theorem a13109 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0327.g13109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13110 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0327.g13110 ⟨a13109, a13108, trivial, trivial⟩

theorem a13111 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0327.g13111 ⟨trivial, trivial, trivial⟩

theorem a13112 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13112 ⟨trivial, a13111, trivial⟩

theorem a13113 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13113 ⟨trivial, a13112, trivial⟩

theorem a13114 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0327.g13114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13115 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0327.g13115 ⟨a13114, a13113, trivial, trivial⟩

theorem a13116 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0327.g13116 ⟨trivial, a13115, trivial⟩

theorem a13117 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0327.g13117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13118 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0327.g13118 ⟨a13117, a13116, trivial, trivial, trivial, a13110, trivial⟩

theorem a13119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0327.g13119 ⟨a13118, a13105, a13096, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
