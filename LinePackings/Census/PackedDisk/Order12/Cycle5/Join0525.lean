module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2100
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2101
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2102
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2103
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0524

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84000 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2100.g84000 ⟨trivial, trivial, trivial⟩

theorem a84001 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84002 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2100.g84002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2100.g84003 ⟨a84002, trivial, trivial, trivial, trivial⟩

theorem a84004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84004 ⟨trivial, a84003, trivial⟩

theorem a84005 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84006 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2100.g84006 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84007 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84007 ⟨trivial, a84006, trivial⟩

theorem a84008 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2100.g84008 ⟨trivial, a84007, trivial, trivial, trivial, trivial, a84005, trivial⟩

theorem a84009 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2100.g84009 ⟨a84008, a84004, a84001, trivial⟩

theorem a84010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84011 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84012 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84012 ⟨trivial, a84011, trivial⟩

theorem a84013 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2100.g84013 ⟨trivial, a84012, trivial, trivial, a84010, trivial⟩

theorem a84014 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2100.g84014 ⟨a84013, a84009, trivial⟩

theorem a84015 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2100.g84015 ⟨a84014, trivial⟩

theorem a84016 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2100.g84016 ⟨trivial, a84015, trivial, a84000, trivial⟩

theorem a84017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2100.g84017 ⟨trivial, trivial, trivial, trivial⟩

theorem a84018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2100.g84018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84019 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2100.g84019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a84018, trivial⟩

theorem a84020 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2100.g84020 ⟨trivial, trivial, a84019, trivial⟩

theorem a84021 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84021 ⟨trivial, a84020, trivial⟩

theorem a84022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2100.g84022 ⟨trivial, a84021, trivial, trivial, trivial, trivial, trivial⟩

theorem a84023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2100.g84023 ⟨a84022, a84017, trivial, trivial⟩

theorem a84024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2100.g84024 ⟨trivial, trivial, trivial, trivial⟩

theorem a84025 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2100.g84025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2100.g84026 ⟨trivial, trivial, a84025, trivial⟩

theorem a84027 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84027 ⟨trivial, a84026, trivial⟩

theorem a84028 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2100.g84028 ⟨trivial, a84027, trivial, trivial, trivial⟩

theorem a84029 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84029 ⟨trivial, a84028, trivial⟩

theorem a84030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2100.g84030 ⟨trivial, a84029, trivial, trivial, trivial, a84024, trivial⟩

theorem a84031 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2100.g84031 ⟨a84030, a84023, trivial⟩

theorem a84032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2100.g84032 ⟨trivial, trivial, trivial, trivial⟩

theorem a84033 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84033 ⟨trivial, a84032, trivial⟩

theorem a84034 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2100.g84034 ⟨trivial, a84033, trivial, trivial⟩

theorem a84035 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2100.g84036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84037 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84037 ⟨trivial, a84036, trivial⟩

theorem a84038 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2100.g84038 ⟨trivial, a84037, a84035, trivial⟩

theorem a84039 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2100.g84039 ⟨trivial, a84038, trivial⟩

theorem a84040 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2101.g84040 ⟨trivial, a84039, trivial, trivial, a84034, trivial⟩

theorem a84041 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2101.g84041 ⟨a84040, a84031, trivial⟩

theorem a84042 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84042 ⟨trivial, a84041, trivial⟩

theorem a84043 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2101.g84043 ⟨trivial, trivial, trivial⟩

theorem a84044 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2101.g84044 ⟨trivial, trivial, a84043, trivial⟩

theorem a84045 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2101.g84045 ⟨trivial, trivial, trivial, trivial⟩

theorem a84046 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2101.g84046 ⟨a84045, trivial⟩

theorem a84047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2101.g84047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84048 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2101.g84048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84049 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84049 ⟨trivial, a84048, trivial⟩

theorem a84050 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84050 ⟨trivial, a84049, trivial⟩

theorem a84051 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2101.g84051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2101.g84052 ⟨a84051, a84050, trivial, trivial, trivial⟩

theorem a84053 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84053 ⟨trivial, a84052, trivial⟩

theorem a84054 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2101.g84054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84055 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2101.g84055 ⟨a84054, a84053, a84047, trivial⟩

theorem a84056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2101.g84056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84057 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2101.g84057 ⟨trivial, trivial, trivial⟩

theorem a84058 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2101.g84058 ⟨trivial, a84057, trivial, trivial, trivial⟩

theorem a84059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84059 ⟨trivial, a84058, trivial⟩

theorem a84060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2101.g84060 ⟨trivial, a84059, a84056, trivial⟩

theorem a84061 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84061 ⟨trivial, a84060, trivial⟩

theorem a84062 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2101.g84062 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84063 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2101.g84063 ⟨a84062, a84061, a84055, trivial⟩

theorem a84064 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2101.g84064 ⟨a84063, trivial⟩

theorem a84065 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 86 Block2101.g84065 ⟨trivial, a84064, trivial, a84046, trivial, trivial, a84044, trivial⟩

theorem a84066 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2101.g84066 ⟨a84065, a84042, a84016, a83999, trivial, a83986, trivial⟩

theorem a84067 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2101.g84067 ⟨a84066, trivial, trivial⟩

theorem a84068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2101.g84068 ⟨a84067, trivial, trivial⟩

theorem a84069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2101.g84069 ⟨trivial, trivial, trivial, trivial⟩

theorem a84070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84070 ⟨trivial, a84069, trivial⟩

theorem a84071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2101.g84071 ⟨trivial, trivial, a84070, trivial⟩

theorem a84072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2101.g84072 ⟨trivial, trivial, trivial⟩

theorem a84073 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2101.g84073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84074 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2101.g84074 ⟨trivial, trivial, a84073, trivial⟩

theorem a84075 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84075 ⟨trivial, a84074, trivial⟩

theorem a84076 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2101.g84076 ⟨trivial, a84075, trivial, trivial, trivial, trivial⟩

theorem a84077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2101.g84077 ⟨a84076, a84072, trivial, trivial⟩

theorem a84078 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2101.g84078 ⟨trivial, a84077, trivial⟩

theorem a84079 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2101.g84079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84080 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2102.g84080 ⟨a84079, a84078, trivial⟩

theorem a84081 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84081 ⟨trivial, a84080, trivial⟩

theorem a84082 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2102.g84082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84083 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2102.g84083 ⟨trivial, trivial, trivial, trivial⟩

theorem a84084 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84084 ⟨trivial, a84083, trivial⟩

theorem a84085 : GoodAt (mkPar 12 5) tab12 [9, 4, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2102.g84085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84086 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 223 Block2102.g84086 ⟨a84085, a84084, trivial, trivial, a84082, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2102.g84087 ⟨a84086, a84081, trivial, trivial, a84071, trivial⟩

theorem a84088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2102.g84088 ⟨a84087, trivial, trivial⟩

theorem a84089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2102.g84089 ⟨trivial, trivial, trivial, trivial⟩

theorem a84090 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84090 ⟨trivial, a84089, trivial⟩

theorem a84091 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2102.g84091 ⟨trivial, trivial, a84090, trivial⟩

theorem a84092 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2102.g84092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2102.g84093 ⟨a84092, trivial, trivial, trivial⟩

theorem a84094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2102.g84094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84095 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2102.g84095 ⟨a84094, a84093, trivial⟩

theorem a84096 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2102.g84096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84097 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2102.g84097 ⟨a84096, a84095, trivial⟩

theorem a84098 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84098 ⟨trivial, a84097, trivial⟩

theorem a84099 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2102.g84099 ⟨trivial, trivial, trivial, trivial⟩

theorem a84100 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2102.g84100 ⟨trivial, trivial, a84099, trivial⟩

theorem a84101 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84101 ⟨trivial, a84100, trivial⟩

theorem a84102 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2102.g84102 ⟨trivial, a84101, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84103 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2102.g84103 ⟨a84102, a84098, trivial, trivial, a84091, trivial⟩

theorem a84104 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2102.g84104 ⟨a84103, trivial, trivial⟩

theorem a84105 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84105 ⟨trivial, a84104, trivial⟩

theorem a84106 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2102.g84106 ⟨trivial, trivial, trivial⟩

theorem a84107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2102.g84107 ⟨trivial, a84106, trivial, trivial⟩

theorem a84108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84108 ⟨trivial, a84107, trivial⟩

theorem a84109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84109 ⟨trivial, a84108, trivial⟩

theorem a84110 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84110 ⟨trivial, a84109, trivial⟩

theorem a84111 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2102.g84111 ⟨trivial, trivial, trivial, trivial⟩

theorem a84112 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84112 ⟨trivial, a84111, trivial⟩

theorem a84113 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2102.g84113 ⟨trivial, a84112, trivial, trivial, trivial, trivial, trivial⟩

theorem a84114 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2102.g84114 ⟨a84113, a84110, trivial, trivial⟩

theorem a84115 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2102.g84115 ⟨trivial, trivial, trivial⟩

theorem a84116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84116 ⟨trivial, a84115, trivial⟩

theorem a84117 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84117 ⟨trivial, a84116, trivial⟩

theorem a84118 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2102.g84118 ⟨trivial, a84117, trivial, trivial⟩

theorem a84119 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2102.g84119 ⟨trivial, a84118, trivial⟩

theorem a84120 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2103.g84120 ⟨trivial, a84119, trivial, trivial, trivial⟩

theorem a84121 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2103.g84121 ⟨trivial, trivial, trivial⟩

theorem a84122 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2103.g84122 ⟨trivial, a84121, trivial, trivial, trivial, trivial⟩

theorem a84123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2103.g84123 ⟨a84122, trivial, trivial, trivial⟩

theorem a84124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2103.g84124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2103.g84125 ⟨a84124, a84123, trivial⟩

theorem a84126 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2103.g84126 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2103.g84127 ⟨a84126, a84125, trivial⟩

theorem a84128 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84128 ⟨trivial, a84127, trivial⟩

theorem a84129 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2103.g84129 ⟨trivial, trivial, trivial, trivial⟩

theorem a84130 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2103.g84130 ⟨trivial, trivial, a84129, trivial⟩

theorem a84131 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84131 ⟨trivial, a84130, trivial⟩

theorem a84132 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2103.g84132 ⟨trivial, a84131, trivial, trivial, trivial, trivial, trivial⟩

theorem a84133 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2103.g84133 ⟨a84132, a84128, trivial, trivial⟩

theorem a84134 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84134 ⟨trivial, a84133, trivial⟩

theorem a84135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2103.g84135 ⟨trivial, trivial, trivial, trivial⟩

theorem a84136 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84136 ⟨trivial, a84135, trivial⟩

theorem a84137 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2103.g84137 ⟨trivial, a84136, trivial, trivial, trivial⟩

theorem a84138 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2103.g84138 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84139 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2103.g84139 ⟨trivial, trivial, trivial, trivial⟩

theorem a84140 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2103.g84140 ⟨trivial, trivial, a84139, trivial⟩

theorem a84141 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84141 ⟨trivial, a84140, trivial⟩

theorem a84142 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2103.g84142 ⟨trivial, a84141, trivial, trivial, trivial⟩

theorem a84143 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2103.g84143 ⟨a84142, trivial⟩

theorem a84144 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2103.g84144 ⟨trivial, a84143, trivial, trivial, trivial⟩

theorem a84145 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2103.g84145 ⟨trivial, trivial, trivial⟩

theorem a84146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2103.g84146 ⟨trivial, trivial, a84145, trivial⟩

theorem a84147 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84147 ⟨trivial, a84146, trivial⟩

theorem a84148 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2103.g84148 ⟨trivial, a84147, trivial, trivial, trivial⟩

theorem a84149 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84149 ⟨trivial, a84148, trivial⟩

theorem a84150 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2103.g84150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84151 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2103.g84151 ⟨a84150, a84149, trivial, a84144, a84138, trivial, trivial, a84137, trivial⟩

theorem a84152 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2103.g84152 ⟨a84151, a84134, trivial, a84120, trivial, trivial, a84114, trivial⟩

theorem a84153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2103.g84153 ⟨a84152, a84105, trivial, trivial, a84088, trivial⟩

theorem a84154 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2103.g84154 ⟨a84153, a84068, trivial⟩

theorem a84155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2103.g84155 ⟨trivial, trivial, trivial, trivial⟩

theorem a84156 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2103.g84156 ⟨trivial, trivial, trivial⟩

theorem a84157 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2103.g84157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84158 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2103.g84158 ⟨trivial, trivial, a84157, trivial⟩

theorem a84159 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2103.g84159 ⟨trivial, a84158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
