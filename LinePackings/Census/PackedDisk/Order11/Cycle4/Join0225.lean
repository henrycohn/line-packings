module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0900
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0901
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0902
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0903
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0224

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a36000 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36000 ⟨trivial, a35999, trivial⟩

theorem a36001 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0900.g36001 ⟨a36000, trivial⟩

theorem a36002 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0900.g36002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36003 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0900.g36003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36004 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36004 ⟨trivial, a36003, trivial⟩

theorem a36005 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0900.g36005 ⟨trivial, a36004, a36002, trivial⟩

theorem a36006 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0900.g36006 ⟨a36005, a36001, a35998, trivial⟩

theorem a36007 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0900.g36007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36008 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0900.g36008 ⟨trivial, trivial, trivial, trivial⟩

theorem a36009 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 12 Block0900.g36009 ⟨trivial, trivial, a36008, a36007, trivial⟩

theorem a36010 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0900.g36010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36011 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0900.g36011 ⟨a36010, trivial, trivial, trivial⟩

theorem a36012 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0900.g36012 ⟨trivial, trivial, a36011, trivial⟩

theorem a36013 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0900.g36013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36014 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0900.g36014 ⟨a36013, trivial, trivial⟩

theorem a36015 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36015 ⟨trivial, a36014, trivial⟩

theorem a36016 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0900.g36016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36017 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0900.g36017 ⟨a36016, a36015, a36012, trivial⟩

theorem a36018 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0900.g36018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36019 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0900.g36019 ⟨a36018, trivial, trivial, trivial, trivial, trivial⟩

theorem a36020 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0900.g36020 ⟨trivial, trivial, trivial, trivial⟩

theorem a36021 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0900.g36021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36022 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0900.g36022 ⟨trivial, trivial, trivial, trivial, trivial, a36021, trivial⟩

theorem a36023 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0900.g36023 ⟨a36022, a36020, a36019, trivial⟩

theorem a36024 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36024 ⟨trivial, a36023, trivial⟩

theorem a36025 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0900.g36025 ⟨trivial, trivial, trivial, trivial⟩

theorem a36026 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0900.g36026 ⟨a36025, a36024, trivial⟩

theorem a36027 : GoodAt (mkPar 11 4) tab11 [2, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0900.g36027 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36028 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0900.g36028 ⟨trivial, trivial, trivial, trivial⟩

theorem a36029 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0900.g36029 ⟨trivial, trivial, a36028, trivial, trivial⟩

theorem a36030 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0900.g36030 ⟨trivial, trivial, trivial, trivial⟩

theorem a36031 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0900.g36031 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36032 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36032 ⟨trivial, a36031, trivial⟩

theorem a36033 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0900.g36033 ⟨trivial, a36032, a36030, trivial⟩

theorem a36034 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0900.g36034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36035 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0900.g36035 ⟨trivial, trivial, trivial, a36034, trivial⟩

theorem a36036 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0900.g36036 ⟨trivial, a36035, trivial⟩

theorem a36037 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0900.g36037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36038 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 3 Block0900.g36038 ⟨a36037, a36036, a36033, a36029, a36027, trivial, trivial, trivial⟩

theorem a36039 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0900.g36039 ⟨a36038, a36026, a36017, a36009, trivial, trivial⟩

theorem a36040 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0901.g36040 ⟨trivial, trivial, trivial, trivial⟩

theorem a36041 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36041 ⟨trivial, a36040, trivial⟩

theorem a36042 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0901.g36042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36043 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0901.g36043 ⟨a36042, a36041, trivial, trivial⟩

theorem a36044 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0901.g36044 ⟨trivial, trivial, a36043, trivial⟩

theorem a36045 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0901.g36045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36046 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0901.g36046 ⟨a36045, trivial, trivial, trivial⟩

theorem a36047 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36047 ⟨trivial, a36046, trivial⟩

theorem a36048 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0901.g36048 ⟨trivial, a36047, a36044, trivial, trivial⟩

theorem a36049 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0901.g36049 ⟨trivial, trivial, trivial, trivial⟩

theorem a36050 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0901.g36050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36051 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0901.g36051 ⟨a36050, trivial, trivial, trivial⟩

theorem a36052 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36052 ⟨trivial, a36051, trivial⟩

theorem a36053 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0901.g36053 ⟨trivial, a36052, a36049, trivial⟩

theorem a36054 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0901.g36054 ⟨trivial, trivial, trivial, trivial⟩

theorem a36055 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 111 Block0901.g36055 ⟨trivial, trivial, a36054, trivial, trivial, trivial, trivial, trivial⟩

theorem a36056 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0901.g36056 ⟨a36055, a36053, trivial, trivial, trivial⟩

theorem a36057 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0901.g36057 ⟨trivial, trivial, trivial, trivial⟩

theorem a36058 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0901.g36058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36059 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0901.g36059 ⟨a36058, trivial, trivial, trivial, trivial⟩

theorem a36060 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36060 ⟨trivial, a36059, trivial⟩

theorem a36061 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0901.g36061 ⟨trivial, a36060, a36057, trivial⟩

theorem a36062 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0901.g36062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36063 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0901.g36063 ⟨trivial, trivial, trivial, trivial⟩

theorem a36064 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0901.g36064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36065 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0901.g36065 ⟨a36064, a36063, a36062, trivial⟩

theorem a36066 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36066 ⟨trivial, a36065, trivial⟩

theorem a36067 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0901.g36067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36068 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0901.g36068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36069 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36069 ⟨trivial, a36068, trivial⟩

theorem a36070 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0901.g36070 ⟨trivial, a36069, trivial, trivial⟩

theorem a36071 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0901.g36071 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36072 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36072 ⟨trivial, a36071, trivial⟩

theorem a36073 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0901.g36073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36074 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0901.g36074 ⟨a36073, a36072, a36070, trivial, trivial, trivial, a36067, trivial⟩

theorem a36075 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0901.g36075 ⟨a36074, a36066, a36061, trivial, trivial, trivial⟩

theorem a36076 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0901.g36076 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36077 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0901.g36077 ⟨trivial, a36076, trivial⟩

theorem a36078 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0901.g36078 ⟨a36077, a36075, trivial⟩

theorem a36079 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0901.g36079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36080 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36080 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36081 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36081 ⟨trivial, a36080, trivial⟩

theorem a36082 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0902.g36082 ⟨trivial, a36081, a36079, trivial⟩

theorem a36083 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0902.g36083 ⟨a36082, a36078, a36056, trivial⟩

theorem a36084 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36084 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36085 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36086 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0902.g36086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36087 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0902.g36087 ⟨a36086, a36085, a36084, trivial, trivial, trivial⟩

theorem a36088 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0902.g36088 ⟨trivial, trivial, trivial, trivial⟩

theorem a36089 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0902.g36089 ⟨trivial, trivial, a36088, trivial, trivial⟩

theorem a36090 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36091 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36092 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36092 ⟨trivial, a36091, trivial⟩

theorem a36093 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0902.g36093 ⟨trivial, a36092, trivial, trivial, trivial, trivial, trivial⟩

theorem a36094 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36094 ⟨trivial, a36093, trivial⟩

theorem a36095 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0902.g36095 ⟨trivial, a36094, a36090, trivial⟩

theorem a36096 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36097 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36098 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36099 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36099 ⟨trivial, a36098, trivial⟩

theorem a36100 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0902.g36100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36101 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0902.g36101 ⟨a36100, a36099, a36097, a36096, trivial, trivial, trivial⟩

theorem a36102 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36102 ⟨trivial, a36101, trivial⟩

theorem a36103 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36103 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36104 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0902.g36104 ⟨trivial, trivial, trivial⟩

theorem a36105 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0902.g36105 ⟨trivial, a36104, trivial, trivial, trivial, trivial, trivial, a36103, trivial⟩

theorem a36106 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0902.g36106 ⟨a36105, a36102, a36095, a36089, trivial, trivial, a36087, trivial⟩

theorem a36107 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0902.g36107 ⟨a36106, a36083, a36048, a36039, trivial⟩

theorem a36108 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36109 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36109 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36110 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36110 ⟨trivial, a36109, trivial⟩

theorem a36111 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0902.g36111 ⟨trivial, a36110, trivial, trivial⟩

theorem a36112 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0902.g36112 ⟨trivial, a36111, trivial, a36108, trivial⟩

theorem a36113 : GoodAt (mkPar 11 4) tab11 [1, 4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36113 ⟨trivial, a36112, trivial⟩

theorem a36114 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0902.g36114 ⟨a36113, a36107, trivial⟩

theorem a36115 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0902.g36115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36116 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36117 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0902.g36117 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36118 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0902.g36118 ⟨trivial, a36117, trivial⟩

theorem a36119 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0902.g36119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36120 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0903.g36120 ⟨a36119, a36118, a36116, a36115, trivial, trivial⟩

theorem a36121 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36122 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36123 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0903.g36123 ⟨trivial, a36122, trivial⟩

theorem a36124 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0903.g36124 ⟨trivial, a36123, trivial, a36121, trivial⟩

theorem a36125 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0903.g36125 ⟨trivial, trivial, a36124, trivial, trivial⟩

theorem a36126 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0903.g36126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36127 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0903.g36127 ⟨a36126, a36125, trivial, a36120, trivial⟩

theorem a36128 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0903.g36128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36129 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0903.g36129 ⟨trivial, trivial, a36128, trivial⟩

theorem a36130 : GoodAt (mkPar 11 4) tab11 [4, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0903.g36130 ⟨trivial, trivial, a36129, trivial, trivial⟩

theorem a36131 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0903.g36131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36132 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0903.g36132 ⟨trivial, a36131, trivial⟩

theorem a36133 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0903.g36133 ⟨trivial, a36132, trivial, trivial, trivial⟩

theorem a36134 : GoodAt (mkPar 11 4) tab11 [5, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0903.g36134 ⟨trivial, trivial, a36133, trivial⟩

theorem a36135 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0903.g36135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36136 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0903.g36136 ⟨trivial, trivial, trivial, trivial⟩

theorem a36137 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0903.g36137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36138 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0903.g36138 ⟨a36137, a36136, a36135, trivial, trivial, trivial⟩

theorem a36139 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36139 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36140 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0903.g36140 ⟨trivial, trivial, a36139, trivial⟩

theorem a36141 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36142 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0903.g36142 ⟨trivial, a36141, trivial⟩

theorem a36143 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0903.g36143 ⟨trivial, a36142, a36140, trivial, trivial⟩

theorem a36144 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36144 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36145 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0903.g36145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36146 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0903.g36146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36147 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0903.g36147 ⟨a36146, a36145, a36144, trivial, trivial, trivial⟩

theorem a36148 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0903.g36148 ⟨trivial, a36147, trivial⟩

theorem a36149 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0903.g36149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36150 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0903.g36150 ⟨a36149, a36148, a36143, trivial, a36138, trivial⟩

theorem a36151 : GoodAt (mkPar 11 4) tab11 [6, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0903.g36151 ⟨trivial, a36150, trivial⟩

theorem a36152 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0903.g36152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36153 : GoodAt (mkPar 11 4) tab11 [0, 8, 7, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0903.g36153 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36154 : GoodAt (mkPar 11 4) tab11 [8, 7, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0903.g36154 ⟨a36153, trivial⟩

theorem a36155 : GoodAt (mkPar 11 4) tab11 [7, 5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 254 Block0903.g36155 ⟨a36154, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a36152, trivial⟩

theorem a36156 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0903.g36156 ⟨a36155, a36151, a36134, a36130, trivial, trivial, trivial, a36127, trivial⟩

theorem a36157 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 0 Block0903.g36157 ⟨a36156, a36114, a36006, a35981, a35972, a35971, trivial⟩

theorem a36158 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0903.g36158 ⟨a36157, trivial⟩

theorem a36159 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0903.g36159 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
