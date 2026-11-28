module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1600
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1601
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1602
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1603
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0399

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64000 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1600.g64000 ⟨a63999, a63998, trivial⟩

theorem a64001 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64001 ⟨trivial, a64000, trivial⟩

theorem a64002 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1600.g64002 ⟨trivial, a64001, trivial, trivial⟩

theorem a64003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1600.g64003 ⟨trivial, trivial, trivial⟩

theorem a64004 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64004 ⟨trivial, a64003, trivial⟩

theorem a64005 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64005 ⟨trivial, a64004, trivial⟩

theorem a64006 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64006 ⟨trivial, a64005, trivial⟩

theorem a64007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1600.g64007 ⟨trivial, trivial, trivial, trivial⟩

theorem a64008 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1600.g64008 ⟨trivial, trivial, a64007, trivial⟩

theorem a64009 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64009 ⟨trivial, a64008, trivial⟩

theorem a64010 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1600.g64010 ⟨trivial, a64009, trivial, trivial⟩

theorem a64011 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1600.g64011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64012 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 95 Block1600.g64012 ⟨a64011, trivial, a64010, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64013 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1600.g64013 ⟨a64012, a64006, a64002, trivial, trivial, a63997, trivial⟩

theorem a64014 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1600.g64014 ⟨a64013, trivial, trivial⟩

theorem a64015 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1600.g64015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1600.g64016 ⟨a64015, trivial, trivial⟩

theorem a64017 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1600.g64017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64018 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1600.g64018 ⟨a64017, trivial, trivial⟩

theorem a64019 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64019 ⟨trivial, a64018, trivial⟩

theorem a64020 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1600.g64020 ⟨trivial, a64019, a64016, trivial⟩

theorem a64021 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1600.g64021 ⟨trivial, trivial, trivial⟩

theorem a64022 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64022 ⟨trivial, a64021, trivial⟩

theorem a64023 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1600.g64023 ⟨trivial, a64022, trivial, trivial⟩

theorem a64024 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1600.g64024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64025 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 23 Block1600.g64025 ⟨a64024, trivial, a64023, trivial, trivial, trivial, trivial⟩

theorem a64026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1600.g64026 ⟨a64025, trivial, trivial⟩

theorem a64027 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64027 ⟨trivial, a64026, trivial⟩

theorem a64028 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1600.g64028 ⟨trivial, trivial, trivial⟩

theorem a64029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64029 ⟨trivial, a64028, trivial⟩

theorem a64030 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64030 ⟨trivial, a64029, trivial⟩

theorem a64031 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1600.g64031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64032 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1600.g64032 ⟨a64031, a64030, trivial, trivial⟩

theorem a64033 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1600.g64033 ⟨trivial, trivial, trivial, trivial⟩

theorem a64034 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64034 ⟨trivial, a64033, trivial⟩

theorem a64035 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1600.g64035 ⟨trivial, a64034, trivial, trivial⟩

theorem a64036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1600.g64036 ⟨trivial, trivial, trivial⟩

theorem a64037 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64037 ⟨trivial, a64036, trivial⟩

theorem a64038 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1600.g64038 ⟨trivial, a64037, trivial, trivial⟩

theorem a64039 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1600.g64039 ⟨trivial, a64038, trivial⟩

theorem a64040 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1601.g64040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64041 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1601.g64041 ⟨a64040, a64039, a64035, trivial, trivial, trivial, a64032, trivial⟩

theorem a64042 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1601.g64042 ⟨a64041, a64027, a64020, a64014, trivial⟩

theorem a64043 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1601.g64043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64044 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64044 ⟨trivial, a64043, trivial⟩

theorem a64045 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1601.g64045 ⟨a64044, a64042, trivial⟩

theorem a64046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1601.g64046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64047 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1601.g64047 ⟨a64046, trivial, trivial⟩

theorem a64048 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1601.g64048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64049 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1601.g64049 ⟨a64048, trivial, trivial⟩

theorem a64050 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64050 ⟨trivial, a64049, trivial⟩

theorem a64051 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1601.g64051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64052 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1601.g64052 ⟨a64051, a64050, trivial, trivial, a64047, trivial⟩

theorem a64053 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1601.g64053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1601.g64054 ⟨trivial, trivial, trivial⟩

theorem a64055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64055 ⟨trivial, a64054, trivial⟩

theorem a64056 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1601.g64056 ⟨trivial, a64055, trivial, trivial⟩

theorem a64057 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1601.g64057 ⟨trivial, trivial, trivial, a64056, trivial⟩

theorem a64058 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1601.g64058 ⟨trivial, trivial, a64057, trivial⟩

theorem a64059 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1601.g64059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64060 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1601.g64060 ⟨trivial, trivial, trivial, a64059, trivial⟩

theorem a64061 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1601.g64061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1601.g64062 ⟨a64061, a64060, trivial⟩

theorem a64063 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64063 ⟨trivial, a64062, trivial⟩

theorem a64064 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1601.g64064 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1601.g64065 ⟨a64064, a64063, trivial⟩

theorem a64066 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64066 ⟨trivial, a64065, trivial⟩

theorem a64067 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1601.g64067 ⟨trivial, trivial, trivial, trivial⟩

theorem a64068 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64068 ⟨trivial, a64067, trivial⟩

theorem a64069 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1601.g64069 ⟨trivial, a64068, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64070 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1601.g64070 ⟨a64069, a64066, trivial, trivial⟩

theorem a64071 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1601.g64071 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64072 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1601.g64072 ⟨a64071, trivial, trivial⟩

theorem a64073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64073 ⟨trivial, a64072, trivial⟩

theorem a64074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64074 ⟨trivial, a64073, trivial⟩

theorem a64075 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64075 ⟨trivial, a64074, trivial⟩

theorem a64076 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1601.g64076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64077 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1601.g64077 ⟨a64076, a64075, trivial, trivial⟩

theorem a64078 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1601.g64078 ⟨trivial, a64077, trivial⟩

theorem a64079 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1601.g64079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64080 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1602.g64080 ⟨a64079, a64078, trivial, trivial, a64070, trivial⟩

theorem a64081 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64081 ⟨trivial, a64080, trivial⟩

theorem a64082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1602.g64082 ⟨trivial, trivial, trivial⟩

theorem a64083 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64083 ⟨trivial, a64082, trivial⟩

theorem a64084 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1602.g64084 ⟨trivial, a64083, trivial, trivial⟩

theorem a64085 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1602.g64085 ⟨trivial, trivial, trivial, trivial, trivial, a64084, trivial⟩

theorem a64086 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1602.g64086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64087 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1602.g64087 ⟨trivial, trivial, a64086, trivial⟩

theorem a64088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1602.g64088 ⟨trivial, trivial, trivial⟩

theorem a64089 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64089 ⟨trivial, a64088, trivial⟩

theorem a64090 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1602.g64090 ⟨trivial, a64089, trivial, trivial, trivial⟩

theorem a64091 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1602.g64091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64092 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64092 ⟨trivial, a64091, trivial⟩

theorem a64093 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1602.g64093 ⟨trivial, a64092, trivial, trivial, trivial, a64090, trivial⟩

theorem a64094 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64094 ⟨trivial, a64093, trivial⟩

theorem a64095 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1602.g64095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64096 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 126 Block1602.g64096 ⟨a64095, a64094, a64087, trivial, trivial, trivial, trivial, trivial, trivial, a64085, trivial⟩

theorem a64097 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1602.g64097 ⟨a64096, a64081, a64058, a64053, trivial, trivial, trivial, a64052, trivial⟩

theorem a64098 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 0 Block1602.g64098 ⟨a64097, a64045, a63991, a63985, a63980, trivial⟩

theorem a64099 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1602.g64099 ⟨trivial, trivial, trivial, trivial⟩

theorem a64100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64100 ⟨trivial, a64099, trivial⟩

theorem a64101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1602.g64101 ⟨trivial, a64100, trivial, trivial⟩

theorem a64102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1602.g64102 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1602.g64103 ⟨a64102, a64101, trivial⟩

theorem a64104 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1602.g64104 ⟨a64103, trivial⟩

theorem a64105 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1602.g64105 ⟨a64104, trivial, trivial⟩

theorem a64106 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1602.g64106 ⟨trivial, trivial, trivial, trivial⟩

theorem a64107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64107 ⟨trivial, a64106, trivial⟩

theorem a64108 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64108 ⟨trivial, a64107, trivial⟩

theorem a64109 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1602.g64109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1602.g64110 ⟨a64109, a64108, trivial, trivial⟩

theorem a64111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1602.g64111 ⟨trivial, a64110, trivial⟩

theorem a64112 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1602.g64112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64113 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1602.g64113 ⟨a64112, a64111, trivial, trivial⟩

theorem a64114 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1602.g64114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64115 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1602.g64115 ⟨a64114, a64113, trivial⟩

theorem a64116 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1602.g64116 ⟨a64115, trivial⟩

theorem a64117 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1602.g64117 ⟨trivial, a64116, trivial, trivial⟩

theorem a64118 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1602.g64118 ⟨a64117, a64105, trivial⟩

theorem a64119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1602.g64119 ⟨trivial, trivial, trivial, trivial⟩

theorem a64120 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1603.g64120 ⟨a64119, trivial⟩

theorem a64121 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1603.g64121 ⟨a64120, trivial⟩

theorem a64122 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1603.g64122 ⟨trivial, trivial, trivial, trivial⟩

theorem a64123 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1603.g64123 ⟨a64122, a64121, trivial⟩

theorem a64124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64124 ⟨trivial, trivial, trivial⟩

theorem a64125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64125 ⟨trivial, a64124, trivial⟩

theorem a64126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1603.g64126 ⟨a64125, trivial⟩

theorem a64127 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64127 ⟨trivial, trivial, trivial⟩

theorem a64128 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64128 ⟨trivial, trivial, trivial⟩

theorem a64129 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64129 ⟨trivial, a64128, trivial⟩

theorem a64130 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1603.g64130 ⟨trivial, a64129, a64127, trivial⟩

theorem a64131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1603.g64131 ⟨a64130, a64126, trivial⟩

theorem a64132 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1603.g64132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64133 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64133 ⟨trivial, trivial, trivial⟩

theorem a64134 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1603.g64134 ⟨trivial, trivial, trivial, trivial⟩

theorem a64135 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1603.g64135 ⟨a64134, trivial, a64133, trivial⟩

theorem a64136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1603.g64136 ⟨trivial, trivial, trivial, trivial⟩

theorem a64137 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1603.g64137 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64138 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64138 ⟨trivial, a64137, trivial⟩

theorem a64139 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1603.g64139 ⟨trivial, a64138, trivial, trivial, trivial, trivial, trivial⟩

theorem a64140 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1603.g64140 ⟨a64139, a64136, trivial, trivial⟩

theorem a64141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1603.g64141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64142 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1603.g64142 ⟨a64141, a64140, trivial⟩

theorem a64143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1603.g64143 ⟨trivial, trivial, trivial, trivial⟩

theorem a64144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1603.g64144 ⟨trivial, trivial, a64143, trivial⟩

theorem a64145 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1603.g64145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64146 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64146 ⟨trivial, a64145, trivial⟩

theorem a64147 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64147 ⟨trivial, a64146, trivial⟩

theorem a64148 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1603.g64148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64149 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1603.g64149 ⟨a64148, a64147, trivial, trivial, trivial, a64144, trivial⟩

theorem a64150 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1603.g64150 ⟨a64149, a64142, trivial⟩

theorem a64151 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64151 ⟨trivial, a64150, trivial⟩

theorem a64152 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64152 ⟨trivial, trivial, trivial⟩

theorem a64153 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64153 ⟨trivial, a64152, trivial⟩

theorem a64154 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1603.g64154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64155 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1603.g64155 ⟨trivial, trivial, trivial⟩

theorem a64156 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1603.g64156 ⟨trivial, trivial, a64155, trivial⟩

theorem a64157 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1603.g64157 ⟨trivial, a64156, trivial⟩

theorem a64158 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 86 Block1603.g64158 ⟨trivial, a64157, trivial, a64154, trivial, trivial, a64153, trivial⟩

theorem a64159 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1603.g64159 ⟨a64158, a64151, a64135, a64132, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
