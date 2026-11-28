module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0800
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0801
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0802
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0803
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0198
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0199

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32000 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0800.g32000 ⟨a31999, a31924, a31856, a31834, trivial⟩

theorem a32001 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0800.g32001 ⟨a32000, a31819, trivial⟩

theorem a32002 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0800.g32002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32003 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0800.g32003 ⟨a32002, trivial, trivial, trivial, trivial, trivial⟩

theorem a32004 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0800.g32004 ⟨a32003, trivial, trivial, trivial⟩

theorem a32005 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0800.g32005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32006 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0800.g32006 ⟨a32005, trivial, trivial, trivial, trivial⟩

theorem a32007 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0800.g32007 ⟨a32006, a32004, trivial⟩

theorem a32008 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32008 ⟨trivial, a32007, trivial⟩

theorem a32009 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32009 ⟨trivial, trivial, trivial⟩

theorem a32010 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0800.g32010 ⟨trivial, trivial, trivial, trivial⟩

theorem a32011 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32011 ⟨trivial, a32010, trivial⟩

theorem a32012 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0800.g32012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32013 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0800.g32013 ⟨a32012, a32011, trivial, trivial, trivial, a32009, trivial⟩

theorem a32014 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0800.g32014 ⟨a32013, a32008, trivial, trivial⟩

theorem a32015 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32015 ⟨trivial, trivial, trivial⟩

theorem a32016 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32016 ⟨trivial, a32015, trivial⟩

theorem a32017 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0800.g32017 ⟨trivial, a32016, trivial, trivial⟩

theorem a32018 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32018 ⟨trivial, a32017, trivial⟩

theorem a32019 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0800.g32019 ⟨a32018, trivial⟩

theorem a32020 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0800.g32020 ⟨trivial, trivial, trivial, trivial⟩

theorem a32021 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32021 ⟨trivial, trivial, trivial⟩

theorem a32022 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32022 ⟨trivial, a32021, trivial⟩

theorem a32023 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0800.g32023 ⟨trivial, a32022, trivial, trivial⟩

theorem a32024 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32024 ⟨trivial, a32023, trivial⟩

theorem a32025 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0800.g32025 ⟨trivial, a32024, a32020, trivial⟩

theorem a32026 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0800.g32026 ⟨a32025, a32019, a32014, trivial⟩

theorem a32027 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32027 ⟨trivial, trivial, trivial⟩

theorem a32028 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32028 ⟨trivial, a32027, trivial⟩

theorem a32029 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0800.g32029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32030 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0800.g32030 ⟨a32029, trivial, trivial, trivial⟩

theorem a32031 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32031 ⟨trivial, trivial, trivial⟩

theorem a32032 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32032 ⟨trivial, a32031, trivial⟩

theorem a32033 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0800.g32033 ⟨trivial, trivial, trivial, trivial, a32032, trivial⟩

theorem a32034 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0800.g32034 ⟨a32033, trivial, a32030, trivial⟩

theorem a32035 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0800.g32035 ⟨trivial, trivial, trivial⟩

theorem a32036 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32036 ⟨trivial, a32035, trivial⟩

theorem a32037 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0800.g32037 ⟨trivial, a32036, trivial⟩

theorem a32038 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0800.g32038 ⟨trivial, trivial, trivial, trivial⟩

theorem a32039 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0800.g32039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32040 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32040 ⟨trivial, a32039, trivial⟩

theorem a32041 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32041 ⟨trivial, a32040, trivial⟩

theorem a32042 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0801.g32042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32043 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0801.g32043 ⟨trivial, trivial, trivial, a32042, trivial⟩

theorem a32044 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0801.g32044 ⟨trivial, trivial, a32043, trivial⟩

theorem a32045 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32045 ⟨trivial, a32044, trivial⟩

theorem a32046 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32047 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0801.g32047 ⟨trivial, trivial, trivial, trivial, trivial, a32046, trivial⟩

theorem a32048 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0801.g32048 ⟨trivial, trivial, trivial, a32047, trivial⟩

theorem a32049 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32050 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0801.g32050 ⟨trivial, trivial, trivial, a32049, trivial⟩

theorem a32051 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32051 ⟨trivial, a32050, trivial⟩

theorem a32052 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32053 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0801.g32053 ⟨a32052, a32051, trivial, trivial, trivial, trivial, a32048, trivial⟩

theorem a32054 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0801.g32054 ⟨a32053, a32045, a32041, a32038, trivial, trivial, trivial⟩

theorem a32055 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0801.g32055 ⟨a32054, a32037, a32034, trivial, trivial⟩

theorem a32056 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0801.g32056 ⟨trivial, trivial, trivial⟩

theorem a32057 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0801.g32057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32058 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0801.g32058 ⟨a32057, a32056, trivial, trivial, trivial⟩

theorem a32059 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32060 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0801.g32060 ⟨trivial, trivial, a32059, trivial⟩

theorem a32061 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32062 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0801.g32062 ⟨trivial, trivial, trivial, a32061, trivial⟩

theorem a32063 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32063 ⟨trivial, a32062, trivial⟩

theorem a32064 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0801.g32064 ⟨trivial, a32063, trivial, trivial, trivial, trivial, trivial, a32060, trivial⟩

theorem a32065 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0801.g32065 ⟨a32064, trivial, a32058, trivial, trivial⟩

theorem a32066 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0801.g32066 ⟨trivial, trivial, trivial, trivial⟩

theorem a32067 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0801.g32067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32068 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32068 ⟨trivial, a32067, trivial⟩

theorem a32069 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32069 ⟨trivial, a32068, trivial⟩

theorem a32070 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0801.g32070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32071 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32071 ⟨trivial, a32070, trivial⟩

theorem a32072 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0801.g32072 ⟨trivial, a32071, a32069, trivial⟩

theorem a32073 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0801.g32073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32074 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0801.g32074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32075 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0801.g32075 ⟨trivial, trivial, a32074, trivial⟩

theorem a32076 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0801.g32076 ⟨trivial, a32075, trivial⟩

theorem a32077 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0801.g32077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32078 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0801.g32078 ⟨a32077, a32076, trivial, a32073, trivial, trivial⟩

theorem a32079 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0801.g32079 ⟨trivial, trivial, trivial, trivial⟩

theorem a32080 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0802.g32080 ⟨trivial, trivial, trivial, trivial⟩

theorem a32081 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32081 ⟨trivial, a32080, trivial⟩

theorem a32082 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0802.g32082 ⟨trivial, a32081, trivial, trivial, trivial, trivial, trivial⟩

theorem a32083 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32083 ⟨trivial, a32082, trivial⟩

theorem a32084 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0802.g32084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32085 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0802.g32085 ⟨a32084, a32083, trivial, a32079, trivial, trivial, trivial, a32078, trivial⟩

theorem a32086 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0802.g32086 ⟨a32085, a32072, a32066, trivial, a32065, trivial⟩

theorem a32087 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0802.g32087 ⟨a32086, a32055, trivial⟩

theorem a32088 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0802.g32088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32089 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0802.g32089 ⟨a32088, trivial, trivial⟩

theorem a32090 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32090 ⟨trivial, a32089, trivial⟩

theorem a32091 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0802.g32091 ⟨a32090, a32087, trivial⟩

theorem a32092 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0802.g32092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32093 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0802.g32093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32094 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0802.g32094 ⟨a32093, trivial, a32092, trivial⟩

theorem a32095 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0802.g32095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32096 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0802.g32096 ⟨a32095, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32097 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0802.g32097 ⟨a32096, trivial, a32094, trivial, trivial⟩

theorem a32098 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0802.g32098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32099 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0802.g32099 ⟨trivial, trivial, a32098, trivial, trivial⟩

theorem a32100 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0802.g32100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32101 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0802.g32101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32102 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32102 ⟨trivial, a32101, trivial⟩

theorem a32103 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0802.g32103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32104 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0802.g32104 ⟨a32103, a32102, trivial, a32100, trivial, trivial, a32099, trivial⟩

theorem a32105 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0802.g32105 ⟨a32104, a32097, trivial⟩

theorem a32106 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0802.g32106 ⟨trivial, trivial, trivial, trivial⟩

theorem a32107 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0802.g32107 ⟨trivial, trivial, a32106, trivial⟩

theorem a32108 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0802.g32108 ⟨trivial, trivial, trivial⟩

theorem a32109 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0802.g32109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32110 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0802.g32110 ⟨a32109, a32108, trivial, trivial⟩

theorem a32111 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32111 ⟨trivial, a32110, trivial⟩

theorem a32112 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0802.g32112 ⟨trivial, a32111, trivial, trivial⟩

theorem a32113 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0802.g32113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32114 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0802.g32114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32115 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0802.g32115 ⟨a32114, trivial, a32113, trivial⟩

theorem a32116 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0802.g32116 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32117 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0802.g32117 ⟨trivial, trivial, a32116, trivial⟩

theorem a32118 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0802.g32118 ⟨trivial, a32117, trivial⟩

theorem a32119 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0802.g32119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32120 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0803.g32120 ⟨a32119, a32118, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32121 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0803.g32121 ⟨a32120, trivial, a32115, trivial, trivial⟩

theorem a32122 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0803.g32122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32123 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0803.g32123 ⟨a32122, trivial, trivial, trivial, trivial⟩

theorem a32124 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32124 ⟨trivial, a32123, trivial⟩

theorem a32125 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0803.g32125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32126 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0803.g32126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32127 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0803.g32127 ⟨a32126, trivial, a32125, trivial, trivial⟩

theorem a32128 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0803.g32128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32129 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32129 ⟨trivial, a32128, trivial⟩

theorem a32130 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0803.g32130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32131 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0803.g32131 ⟨a32130, a32129, trivial, trivial, trivial, trivial, a32127, trivial⟩

theorem a32132 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0803.g32132 ⟨a32131, a32124, a32121, trivial⟩

theorem a32133 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32133 ⟨trivial, a32132, trivial⟩

theorem a32134 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0803.g32134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32135 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0803.g32135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32136 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32136 ⟨trivial, a32135, trivial⟩

theorem a32137 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0803.g32137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32138 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0803.g32138 ⟨a32137, a32136, a32134, trivial⟩

theorem a32139 : GoodAt (mkPar 11 4) tab11 [1, 4, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0803.g32139 ⟨trivial, trivial, trivial⟩

theorem a32140 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0803.g32140 ⟨trivial, a32139, trivial, trivial⟩

theorem a32141 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0803.g32141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32142 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0803.g32142 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32143 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32143 ⟨trivial, a32142, trivial⟩

theorem a32144 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0803.g32144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32145 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0803.g32145 ⟨a32144, a32143, trivial, a32141, trivial⟩

theorem a32146 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32146 ⟨trivial, a32145, trivial⟩

theorem a32147 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0803.g32147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32148 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0803.g32148 ⟨a32147, a32146, trivial, a32140, trivial, trivial, trivial, a32138, trivial⟩

theorem a32149 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0803.g32149 ⟨a32148, a32133, trivial, a32112, a32107, trivial, a32105, trivial⟩

theorem a32150 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0803.g32150 ⟨a32149, a32091, a32028, trivial, trivial⟩

theorem a32151 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0803.g32151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32152 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0803.g32152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32153 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0803.g32153 ⟨a32152, a32151, trivial⟩

theorem a32154 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32154 ⟨trivial, a32153, trivial⟩

theorem a32155 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0803.g32155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32156 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0803.g32156 ⟨a32155, a32154, trivial, trivial, trivial⟩

theorem a32157 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0803.g32157 ⟨trivial, a32156, trivial⟩

theorem a32158 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0803.g32158 ⟨a32157, a32150, trivial⟩

theorem a32159 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0803.g32159 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
