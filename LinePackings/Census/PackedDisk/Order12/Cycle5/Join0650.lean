module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2600
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2601
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2602
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2603
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0648
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0649

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a104000 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104000 ⟨trivial, a103999, trivial⟩

theorem a104001 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2600.g104001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104002 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2600.g104002 ⟨a104001, a104000, a103996, a103994, trivial⟩

theorem a104003 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104004 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104005 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104005 ⟨trivial, a104004, trivial⟩

theorem a104006 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2600.g104006 ⟨trivial, a104005, a104003, trivial⟩

theorem a104007 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2600.g104007 ⟨trivial, trivial, a104006, trivial⟩

theorem a104008 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2600.g104008 ⟨trivial, trivial, a104007, trivial, trivial⟩

theorem a104009 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104009 ⟨trivial, trivial, trivial, trivial⟩

theorem a104010 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104010 ⟨trivial, a104009, trivial⟩

theorem a104011 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2600.g104011 ⟨trivial, a104010, trivial, trivial, trivial⟩

theorem a104012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104013 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104013 ⟨trivial, a104012, trivial⟩

theorem a104014 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2600.g104014 ⟨trivial, a104013, trivial, a104011, trivial⟩

theorem a104015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104016 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104017 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2600.g104017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104018 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2600.g104018 ⟨a104017, trivial, a104016, trivial⟩

theorem a104019 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104019 ⟨trivial, a104018, trivial⟩

theorem a104020 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2600.g104020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2600.g104021 ⟨a104020, a104019, a104015, trivial, trivial⟩

theorem a104022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104022 ⟨trivial, trivial, trivial, trivial⟩

theorem a104023 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2600.g104023 ⟨trivial, trivial, a104022, trivial⟩

theorem a104024 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104024 ⟨trivial, trivial, trivial, trivial⟩

theorem a104025 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104025 ⟨trivial, a104024, trivial⟩

theorem a104026 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2600.g104026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2600.g104027 ⟨a104026, a104025, a104023, trivial, trivial⟩

theorem a104028 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104028 ⟨trivial, a104027, trivial⟩

theorem a104029 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2600.g104029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104030 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2600.g104030 ⟨a104029, a104028, trivial, a104021, trivial⟩

theorem a104031 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2600.g104031 ⟨trivial, a104030, trivial⟩

theorem a104032 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2600.g104032 ⟨trivial, a104031, a104014, trivial⟩

theorem a104033 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2600.g104033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2600.g104034 ⟨trivial, trivial, a104033, trivial, trivial⟩

theorem a104035 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2600.g104035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104036 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2600.g104036 ⟨a104035, a104034, trivial, trivial⟩

theorem a104037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104037 ⟨trivial, trivial, trivial, trivial⟩

theorem a104038 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104038 ⟨trivial, trivial, trivial, trivial⟩

theorem a104039 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2600.g104039 ⟨trivial, trivial, trivial, trivial⟩

theorem a104040 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104040 ⟨trivial, a104039, trivial⟩

theorem a104041 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2601.g104041 ⟨trivial, a104040, a104038, a104037, trivial⟩

theorem a104042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2601.g104042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104043 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2601.g104043 ⟨trivial, trivial, a104042, trivial⟩

theorem a104044 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2601.g104044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2601.g104045 ⟨a104044, a104043, trivial, trivial⟩

theorem a104046 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104046 ⟨trivial, a104045, trivial⟩

theorem a104047 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2601.g104047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104048 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2601.g104048 ⟨a104047, a104046, a104041, a104036, trivial⟩

theorem a104049 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104049 ⟨trivial, a104048, trivial⟩

theorem a104050 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2601.g104050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104051 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2601.g104051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104052 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2601.g104052 ⟨a104051, trivial⟩

theorem a104053 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2601.g104053 ⟨a104052, trivial, trivial⟩

theorem a104054 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2601.g104054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104055 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2601.g104055 ⟨a104054, trivial⟩

theorem a104056 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2601.g104056 ⟨a104055, a104053, trivial, trivial, trivial, trivial, trivial, trivial, a104050, trivial⟩

theorem a104057 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2601.g104057 ⟨a104056, a104049, a104032, a104008, trivial, trivial, trivial, a104002, trivial⟩

theorem a104058 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2601.g104058 ⟨a104057, a103990, a103889, a103779, a103769, trivial⟩

theorem a104059 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2601.g104059 ⟨trivial, trivial, trivial, trivial⟩

theorem a104060 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2601.g104060 ⟨trivial, a104059, trivial, trivial⟩

theorem a104061 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2601.g104061 ⟨trivial, trivial, trivial, trivial⟩

theorem a104062 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2601.g104062 ⟨trivial, trivial, a104061, trivial⟩

theorem a104063 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104063 ⟨trivial, a104062, trivial⟩

theorem a104064 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2601.g104064 ⟨trivial, a104063, trivial, trivial⟩

theorem a104065 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2601.g104065 ⟨trivial, trivial, trivial, trivial⟩

theorem a104066 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2601.g104066 ⟨trivial, trivial, trivial, trivial⟩

theorem a104067 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2601.g104067 ⟨trivial, a104066, a104065, trivial⟩

theorem a104068 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2601.g104068 ⟨a104067, trivial⟩

theorem a104069 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2601.g104069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104070 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2601.g104070 ⟨a104069, a104068, a104064, trivial, a104060, trivial⟩

theorem a104071 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104071 ⟨trivial, a104070, trivial⟩

theorem a104072 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2601.g104072 ⟨a104071, a104058, trivial⟩

theorem a104073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2601.g104073 ⟨trivial, trivial, trivial⟩

theorem a104074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2601.g104074 ⟨trivial, a104073, trivial, trivial⟩

theorem a104075 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2601.g104075 ⟨trivial, trivial, trivial, trivial⟩

theorem a104076 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2601.g104076 ⟨trivial, a104075, trivial⟩

theorem a104077 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2601.g104077 ⟨trivial, a104076, trivial, trivial, trivial⟩

theorem a104078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2601.g104078 ⟨trivial, trivial, a104077, trivial, trivial⟩

theorem a104079 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2601.g104079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104080 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2602.g104080 ⟨a104079, a104078, a104074, trivial⟩

theorem a104081 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104081 ⟨trivial, trivial, trivial, trivial⟩

theorem a104082 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104082 ⟨trivial, trivial, trivial, trivial⟩

theorem a104083 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104083 ⟨trivial, trivial, trivial, trivial⟩

theorem a104084 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2602.g104084 ⟨trivial, trivial, a104083, trivial⟩

theorem a104085 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104085 ⟨trivial, a104084, trivial⟩

theorem a104086 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2602.g104086 ⟨trivial, a104085, trivial, a104082, trivial⟩

theorem a104087 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104087 ⟨trivial, trivial, trivial, trivial⟩

theorem a104088 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2602.g104088 ⟨trivial, trivial, a104087, trivial⟩

theorem a104089 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104089 ⟨trivial, a104088, trivial⟩

theorem a104090 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block2602.g104090 ⟨trivial, a104089, trivial, a104086, a104081, trivial⟩

theorem a104091 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104091 ⟨trivial, trivial, trivial, trivial⟩

theorem a104092 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104092 ⟨trivial, trivial, trivial, trivial⟩

theorem a104093 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2602.g104093 ⟨trivial, a104092, a104091, trivial⟩

theorem a104094 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104094 ⟨trivial, trivial, trivial, trivial⟩

theorem a104095 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104095 ⟨trivial, trivial, trivial, trivial⟩

theorem a104096 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104096 ⟨trivial, a104095, trivial⟩

theorem a104097 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2602.g104097 ⟨trivial, a104096, trivial, trivial⟩

theorem a104098 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2602.g104098 ⟨trivial, a104097, a104094, trivial⟩

theorem a104099 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104099 ⟨trivial, a104098, trivial⟩

theorem a104100 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2602.g104100 ⟨trivial, a104099, trivial, a104093, trivial⟩

theorem a104101 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2602.g104101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104102 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2602.g104102 ⟨trivial, a104101, trivial, trivial⟩

theorem a104103 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2602.g104103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104104 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2602.g104104 ⟨a104103, a104102, trivial, trivial⟩

theorem a104105 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104105 ⟨trivial, trivial, trivial, trivial⟩

theorem a104106 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2602.g104106 ⟨trivial, trivial, trivial, trivial⟩

theorem a104107 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104107 ⟨trivial, a104106, trivial⟩

theorem a104108 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2602.g104108 ⟨trivial, a104107, trivial, a104105, trivial⟩

theorem a104109 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2602.g104109 ⟨trivial, trivial, a104108, trivial, trivial⟩

theorem a104110 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2602.g104110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104111 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2602.g104111 ⟨a104110, a104109, a104104, trivial⟩

theorem a104112 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2602.g104112 ⟨trivial, a104111, trivial⟩

theorem a104113 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2602.g104113 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104114 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 479 Block2602.g104114 ⟨trivial, trivial, trivial, a104113, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104115 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2602.g104115 ⟨a104114, a104112, a104100, a104090, trivial, a104080, trivial⟩

theorem a104116 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2602.g104116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104117 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2602.g104117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104118 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2602.g104118 ⟨trivial, trivial, a104117, trivial⟩

theorem a104119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2602.g104119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2603.g104120 ⟨trivial, trivial, a104119, trivial⟩

theorem a104121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2603.g104121 ⟨trivial, a104120, trivial, trivial⟩

theorem a104122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2603.g104122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104123 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2603.g104123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104124 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2603.g104124 ⟨trivial, trivial, a104123, trivial⟩

theorem a104125 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2603.g104125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104126 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2603.g104126 ⟨a104125, a104124, trivial, trivial⟩

theorem a104127 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2603.g104127 ⟨trivial, a104126, trivial⟩

theorem a104128 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2603.g104128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104129 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2603.g104129 ⟨a104128, a104127, a104122, a104121, trivial⟩

theorem a104130 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104130 ⟨trivial, trivial, trivial, trivial⟩

theorem a104131 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104131 ⟨trivial, trivial, trivial, trivial⟩

theorem a104132 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2603.g104132 ⟨trivial, trivial, a104131, trivial⟩

theorem a104133 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104133 ⟨trivial, trivial, trivial, trivial⟩

theorem a104134 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2603.g104134 ⟨trivial, trivial, a104133, trivial⟩

theorem a104135 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2603.g104135 ⟨trivial, a104134, trivial⟩

theorem a104136 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2603.g104136 ⟨trivial, a104135, a104132, a104130, trivial⟩

theorem a104137 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104137 ⟨trivial, trivial, trivial, trivial⟩

theorem a104138 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104138 ⟨trivial, trivial, trivial, trivial⟩

theorem a104139 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2603.g104139 ⟨trivial, a104138, a104137, trivial⟩

theorem a104140 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2603.g104140 ⟨trivial, trivial, a104139, trivial⟩

theorem a104141 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2603.g104141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2603.g104142 ⟨trivial, trivial, a104141, trivial, trivial⟩

theorem a104143 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2603.g104143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104144 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2603.g104144 ⟨a104143, a104142, trivial, trivial⟩

theorem a104145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104145 ⟨trivial, trivial, trivial, trivial⟩

theorem a104146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104146 ⟨trivial, trivial, trivial, trivial⟩

theorem a104147 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104147 ⟨trivial, trivial, trivial, trivial⟩

theorem a104148 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2603.g104148 ⟨trivial, a104147, trivial⟩

theorem a104149 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2603.g104149 ⟨trivial, a104148, a104146, trivial⟩

theorem a104150 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2603.g104150 ⟨trivial, trivial, a104149, a104145, trivial⟩

theorem a104151 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2603.g104151 ⟨trivial, trivial, trivial, trivial⟩

theorem a104152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2603.g104152 ⟨trivial, a104151, trivial, trivial⟩

theorem a104153 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2603.g104153 ⟨trivial, a104152, trivial⟩

theorem a104154 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2603.g104154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104155 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2603.g104155 ⟨a104154, a104153, a104150, a104144, trivial⟩

theorem a104156 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2603.g104156 ⟨trivial, a104155, trivial⟩

theorem a104157 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2603.g104157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104158 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2603.g104158 ⟨a104157, trivial⟩

theorem a104159 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2603.g104159 ⟨a104158, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
