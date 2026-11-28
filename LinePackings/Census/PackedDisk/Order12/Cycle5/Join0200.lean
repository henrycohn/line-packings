module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0800
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0801
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0802
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0803
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0199

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0800.g32000 ⟨trivial, trivial, trivial, trivial⟩

theorem a32001 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32001 ⟨trivial, a32000, trivial⟩

theorem a32002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0800.g32002 ⟨trivial, a32001, trivial, trivial, trivial⟩

theorem a32003 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0800.g32003 ⟨trivial, trivial, trivial, trivial⟩

theorem a32004 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0800.g32004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32005 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0800.g32005 ⟨a32004, trivial⟩

theorem a32006 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0800.g32006 ⟨trivial, a32005, a32003, trivial, trivial, a32002, trivial⟩

theorem a32007 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0800.g32007 ⟨a32006, a31999, a31990, trivial⟩

theorem a32008 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0800.g32008 ⟨trivial, trivial, trivial, trivial⟩

theorem a32009 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32009 ⟨trivial, a32008, trivial⟩

theorem a32010 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0800.g32010 ⟨a32009, a32007, trivial⟩

theorem a32011 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0800.g32011 ⟨a32010, a31975, trivial⟩

theorem a32012 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0800.g32012 ⟨trivial, trivial, trivial⟩

theorem a32013 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0800.g32013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0800.g32014 ⟨a32013, a32012, trivial, trivial⟩

theorem a32015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0800.g32015 ⟨trivial, trivial, trivial⟩

theorem a32016 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32016 ⟨trivial, a32015, trivial⟩

theorem a32017 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0800.g32017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32018 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0800.g32018 ⟨a32017, a32016, trivial, trivial⟩

theorem a32019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0800.g32019 ⟨trivial, trivial, trivial, trivial⟩

theorem a32020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32020 ⟨trivial, a32019, trivial⟩

theorem a32021 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32021 ⟨trivial, a32020, trivial⟩

theorem a32022 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0800.g32022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32023 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0800.g32023 ⟨a32022, a32021, trivial, trivial⟩

theorem a32024 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32024 ⟨trivial, a32023, trivial⟩

theorem a32025 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0800.g32025 ⟨trivial, a32024, trivial, a32018, trivial⟩

theorem a32026 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0800.g32026 ⟨trivial, trivial, trivial, trivial⟩

theorem a32027 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32027 ⟨trivial, a32026, trivial⟩

theorem a32028 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32028 ⟨trivial, a32027, trivial⟩

theorem a32029 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0800.g32029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32030 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0800.g32030 ⟨a32029, a32028, trivial, trivial⟩

theorem a32031 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0800.g32031 ⟨trivial, a32030, trivial⟩

theorem a32032 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0800.g32032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32033 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0800.g32033 ⟨a32032, a32031, a32025, a32014, trivial⟩

theorem a32034 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0800.g32034 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32035 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0800.g32035 ⟨trivial, trivial, a32034, trivial⟩

theorem a32036 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0800.g32036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0800.g32037 ⟨a32036, a32035, trivial, trivial⟩

theorem a32038 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0800.g32038 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32039 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0800.g32039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32040 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0801.g32040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32041 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32041 ⟨trivial, a32040, trivial⟩

theorem a32042 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0801.g32042 ⟨trivial, a32041, trivial, a32039, trivial⟩

theorem a32043 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0801.g32043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32044 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32044 ⟨trivial, a32043, trivial⟩

theorem a32045 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 21 Block0801.g32045 ⟨trivial, a32044, trivial, a32042, trivial, trivial⟩

theorem a32046 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0801.g32046 ⟨trivial, trivial, trivial, trivial⟩

theorem a32047 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32047 ⟨trivial, a32046, trivial⟩

theorem a32048 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0801.g32048 ⟨trivial, a32047, trivial, trivial, trivial⟩

theorem a32049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0801.g32049 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32050 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0801.g32050 ⟨trivial, trivial, a32049, trivial⟩

theorem a32051 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0801.g32051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32052 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32052 ⟨a32051, a32050, trivial, trivial⟩

theorem a32053 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32053 ⟨trivial, a32052, trivial⟩

theorem a32054 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0801.g32054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32055 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0801.g32055 ⟨a32054, a32053, a32048, a32045, a32038, trivial, trivial, a32037, trivial⟩

theorem a32056 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32056 ⟨a32055, a32033, trivial, trivial⟩

theorem a32057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0801.g32057 ⟨trivial, trivial, trivial⟩

theorem a32058 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0801.g32058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32059 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32059 ⟨a32058, a32057, trivial, trivial⟩

theorem a32060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32060 ⟨trivial, a32059, trivial⟩

theorem a32061 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32061 ⟨trivial, a32060, trivial⟩

theorem a32062 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0801.g32062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32063 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0801.g32063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32064 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32064 ⟨trivial, a32063, trivial⟩

theorem a32065 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32065 ⟨trivial, a32064, trivial⟩

theorem a32066 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0801.g32066 ⟨trivial, trivial, a32065, trivial, trivial, trivial, a32062, trivial⟩

theorem a32067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32067 ⟨a32066, a32061, trivial, trivial⟩

theorem a32068 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0801.g32068 ⟨trivial, trivial, trivial, trivial⟩

theorem a32069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32069 ⟨trivial, a32068, trivial⟩

theorem a32070 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32070 ⟨trivial, a32069, trivial⟩

theorem a32071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0801.g32071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32072 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32072 ⟨a32071, a32070, trivial, trivial⟩

theorem a32073 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32073 ⟨trivial, a32072, trivial⟩

theorem a32074 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32074 ⟨trivial, a32073, trivial⟩

theorem a32075 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0801.g32075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32076 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32076 ⟨trivial, a32075, trivial⟩

theorem a32077 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0801.g32077 ⟨trivial, a32076, trivial⟩

theorem a32078 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0801.g32078 ⟨trivial, trivial, a32077, trivial, trivial, trivial, trivial, trivial⟩

theorem a32079 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0801.g32079 ⟨a32078, a32074, trivial, trivial⟩

theorem a32080 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32080 ⟨trivial, a32079, trivial⟩

theorem a32081 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0802.g32081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32082 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0802.g32082 ⟨a32081, a32080, trivial, a32067, trivial⟩

theorem a32083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0802.g32083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32084 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0802.g32084 ⟨a32083, trivial, trivial, trivial⟩

theorem a32085 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0802.g32085 ⟨trivial, trivial, trivial⟩

theorem a32086 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0802.g32086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32087 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0802.g32087 ⟨a32086, a32085, trivial, trivial⟩

theorem a32088 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32088 ⟨trivial, a32087, trivial⟩

theorem a32089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0802.g32089 ⟨trivial, a32088, trivial, a32084, trivial⟩

theorem a32090 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0802.g32090 ⟨trivial, trivial, trivial⟩

theorem a32091 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0802.g32091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32092 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0802.g32092 ⟨a32091, a32090, trivial, trivial⟩

theorem a32093 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32093 ⟨trivial, a32092, trivial⟩

theorem a32094 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0802.g32094 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32095 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0802.g32095 ⟨a32094, a32093, a32089, trivial⟩

theorem a32096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0802.g32096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32097 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0802.g32097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32098 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32098 ⟨trivial, a32097, trivial⟩

theorem a32099 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0802.g32099 ⟨trivial, a32098, trivial, trivial, trivial⟩

theorem a32100 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0802.g32100 ⟨trivial, trivial, trivial, a32099, trivial⟩

theorem a32101 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0802.g32101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32102 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0802.g32102 ⟨trivial, trivial, trivial, trivial⟩

theorem a32103 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32103 ⟨trivial, a32102, trivial⟩

theorem a32104 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0802.g32104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32105 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0802.g32105 ⟨a32104, a32103, a32101, a32100, trivial, trivial, trivial, a32096, trivial⟩

theorem a32106 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0802.g32106 ⟨a32105, a32095, trivial, trivial⟩

theorem a32107 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0802.g32107 ⟨trivial, trivial, trivial, trivial⟩

theorem a32108 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32108 ⟨trivial, a32107, trivial⟩

theorem a32109 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0802.g32109 ⟨a32108, a32106, trivial⟩

theorem a32110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0802.g32110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32111 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0802.g32111 ⟨trivial, trivial, trivial, trivial, a32110, trivial⟩

theorem a32112 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0802.g32112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32113 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32113 ⟨trivial, a32112, trivial⟩

theorem a32114 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0802.g32114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0802.g32115 ⟨a32114, a32113, trivial, trivial⟩

theorem a32116 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0802.g32116 ⟨trivial, a32115, trivial⟩

theorem a32117 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0802.g32117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32118 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0802.g32118 ⟨a32117, a32116, a32111, trivial, trivial⟩

theorem a32119 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0802.g32119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32120 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0803.g32120 ⟨trivial, trivial, trivial, a32119, trivial, trivial⟩

theorem a32121 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0803.g32121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32122 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0803.g32122 ⟨trivial, trivial, trivial⟩

theorem a32123 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0803.g32123 ⟨trivial, a32122, trivial, trivial, trivial⟩

theorem a32124 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32124 ⟨trivial, a32123, trivial⟩

theorem a32125 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0803.g32125 ⟨trivial, a32124, trivial, a32121, trivial⟩

theorem a32126 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0803.g32126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0803.g32127 ⟨trivial, trivial, trivial, trivial⟩

theorem a32128 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32128 ⟨trivial, a32127, trivial⟩

theorem a32129 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0803.g32129 ⟨trivial, a32128, a32126, trivial, trivial⟩

theorem a32130 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32130 ⟨trivial, a32129, trivial⟩

theorem a32131 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0803.g32131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32132 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0803.g32132 ⟨a32131, a32130, trivial, a32125, a32120, trivial, trivial, a32118, trivial⟩

theorem a32133 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0803.g32133 ⟨a32132, a32109, a32082, a32056, trivial⟩

theorem a32134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0803.g32134 ⟨trivial, trivial, trivial, trivial⟩

theorem a32135 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32135 ⟨trivial, a32134, trivial⟩

theorem a32136 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0803.g32136 ⟨trivial, trivial, a32135, trivial⟩

theorem a32137 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0803.g32137 ⟨trivial, trivial, trivial⟩

theorem a32138 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32138 ⟨trivial, a32137, trivial⟩

theorem a32139 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0803.g32139 ⟨trivial, a32138, a32136, trivial, trivial⟩

theorem a32140 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0803.g32140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0803.g32141 ⟨a32140, trivial, trivial⟩

theorem a32142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32142 ⟨trivial, a32141, trivial⟩

theorem a32143 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0803.g32143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32144 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0803.g32144 ⟨a32143, a32142, trivial, trivial⟩

theorem a32145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0803.g32145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0803.g32146 ⟨a32145, trivial, trivial⟩

theorem a32147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32147 ⟨trivial, a32146, trivial⟩

theorem a32148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0803.g32148 ⟨trivial, a32147, trivial, trivial⟩

theorem a32149 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32149 ⟨trivial, a32148, trivial⟩

theorem a32150 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0803.g32150 ⟨trivial, a32149, a32144, trivial⟩

theorem a32151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0803.g32151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32152 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0803.g32152 ⟨trivial, trivial, trivial⟩

theorem a32153 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0803.g32153 ⟨trivial, a32152, a32151, trivial⟩

theorem a32154 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32154 ⟨trivial, a32153, trivial⟩

theorem a32155 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0803.g32155 ⟨a32154, trivial⟩

theorem a32156 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0803.g32156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0803.g32157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32158 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0803.g32158 ⟨trivial, a32157, trivial⟩

theorem a32159 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0803.g32159 ⟨trivial, a32158, a32156, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
