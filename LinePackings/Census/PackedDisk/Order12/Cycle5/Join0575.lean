module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2300
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2301
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2302
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2303
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0574

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2300.g92000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92001 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2300.g92001 ⟨trivial, trivial, a92000, trivial⟩

theorem a92002 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92002 ⟨trivial, a92001, trivial⟩

theorem a92003 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92003 ⟨trivial, a92002, trivial⟩

theorem a92004 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2300.g92004 ⟨trivial, trivial, trivial, trivial⟩

theorem a92005 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2300.g92005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92004, trivial⟩

theorem a92006 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2300.g92006 ⟨a92005, a92003, trivial, a91999, trivial, trivial, a91998, trivial⟩

theorem a92007 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2300.g92007 ⟨a92006, a91992, trivial, trivial⟩

theorem a92008 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92008 ⟨trivial, a92007, trivial⟩

theorem a92009 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2300.g92009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92010 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92010 ⟨trivial, a92009, trivial⟩

theorem a92011 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92011 ⟨trivial, a92010, trivial⟩

theorem a92012 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92012 ⟨trivial, a92011, trivial⟩

theorem a92013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2300.g92013 ⟨trivial, trivial, trivial, trivial, trivial, a92012, trivial⟩

theorem a92014 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2300.g92014 ⟨trivial, trivial, a92013, trivial⟩

theorem a92015 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2300.g92015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2300.g92016 ⟨trivial, trivial, trivial, a92015, trivial⟩

theorem a92017 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92017 ⟨trivial, a92016, trivial⟩

theorem a92018 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2300.g92018 ⟨trivial, trivial, a92017, trivial⟩

theorem a92019 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92019 ⟨trivial, a92018, trivial⟩

theorem a92020 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2300.g92020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92021 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2300.g92021 ⟨a92020, trivial⟩

theorem a92022 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2300.g92022 ⟨trivial, trivial, a92021, trivial⟩

theorem a92023 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2300.g92023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92022, trivial⟩

theorem a92024 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2300.g92024 ⟨a92023, a92019, trivial, a92014, trivial, trivial⟩

theorem a92025 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2300.g92025 ⟨trivial, trivial, trivial⟩

theorem a92026 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2300.g92026 ⟨trivial, a92025, trivial, trivial, trivial⟩

theorem a92027 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2300.g92027 ⟨trivial, trivial, a92026, trivial⟩

theorem a92028 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2300.g92028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92029 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2300.g92029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92030 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92030 ⟨trivial, a92029, trivial⟩

theorem a92031 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2300.g92031 ⟨trivial, a92030, trivial, a92028, trivial⟩

theorem a92032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2300.g92032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92033 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2300.g92033 ⟨trivial, trivial, trivial, a92032, trivial⟩

theorem a92034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2300.g92034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92035 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92035 ⟨trivial, a92034, trivial⟩

theorem a92036 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92036 ⟨trivial, a92035, trivial⟩

theorem a92037 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2300.g92037 ⟨trivial, a92036, trivial⟩

theorem a92038 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2300.g92038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92039 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2300.g92039 ⟨a92038, a92037, a92033, trivial, trivial⟩

theorem a92040 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92040 ⟨trivial, a92039, trivial⟩

theorem a92041 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2301.g92041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92042 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2301.g92042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92043 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2301.g92043 ⟨a92042, trivial⟩

theorem a92044 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2301.g92044 ⟨a92043, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92041, trivial⟩

theorem a92045 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2301.g92045 ⟨a92044, a92040, trivial, a92031, a92027, trivial, trivial, trivial, trivial, a92024, trivial⟩

theorem a92046 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2301.g92046 ⟨a92045, a92008, a91980, a91971, a91952, trivial, trivial, a91948, trivial⟩

theorem a92047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2301.g92047 ⟨a92046, a91902, trivial, trivial⟩

theorem a92048 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92049 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2301.g92049 ⟨a92048, trivial, trivial, trivial, trivial⟩

theorem a92050 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92050 ⟨trivial, a92049, trivial⟩

theorem a92051 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92052 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2301.g92052 ⟨a92051, a92050, trivial, trivial, trivial⟩

theorem a92053 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92053 ⟨trivial, a92052, trivial⟩

theorem a92054 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2301.g92054 ⟨a92053, trivial⟩

theorem a92055 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92056 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2301.g92056 ⟨a92055, trivial, trivial, trivial, trivial⟩

theorem a92057 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92057 ⟨trivial, a92056, trivial⟩

theorem a92058 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92059 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2301.g92059 ⟨a92058, a92057, trivial, trivial, trivial⟩

theorem a92060 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92061 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2301.g92061 ⟨a92060, trivial, trivial, trivial, trivial⟩

theorem a92062 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92062 ⟨trivial, a92061, trivial⟩

theorem a92063 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2301.g92063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92064 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2301.g92064 ⟨a92063, a92062, trivial, trivial, trivial⟩

theorem a92065 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92065 ⟨trivial, a92064, trivial⟩

theorem a92066 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2301.g92066 ⟨trivial, a92065, a92059, trivial⟩

theorem a92067 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2301.g92067 ⟨a92066, a92054, trivial⟩

theorem a92068 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2301.g92068 ⟨trivial, trivial, trivial⟩

theorem a92069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92069 ⟨trivial, a92068, trivial⟩

theorem a92070 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92070 ⟨trivial, a92069, trivial⟩

theorem a92071 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2301.g92071 ⟨trivial, trivial, trivial⟩

theorem a92072 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2301.g92072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92073 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2301.g92073 ⟨a92072, trivial, a92071, trivial⟩

theorem a92074 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2301.g92074 ⟨trivial, trivial, trivial⟩

theorem a92075 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2301.g92075 ⟨trivial, trivial, trivial⟩

theorem a92076 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2301.g92076 ⟨trivial, a92075, trivial⟩

theorem a92077 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2301.g92077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92078 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2301.g92078 ⟨trivial, trivial, trivial, trivial, trivial, a92077, trivial⟩

theorem a92079 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2301.g92079 ⟨a92078, a92076, a92074, trivial, trivial, a92073, trivial⟩

theorem a92080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2302.g92080 ⟨a92079, a92070, trivial, trivial⟩

theorem a92081 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2302.g92081 ⟨trivial, trivial, trivial, trivial⟩

theorem a92082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2302.g92082 ⟨a92081, trivial, a92080, trivial⟩

theorem a92083 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92083 ⟨trivial, trivial, trivial⟩

theorem a92084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92084 ⟨trivial, a92083, trivial⟩

theorem a92085 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92085 ⟨trivial, a92084, trivial⟩

theorem a92086 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92086 ⟨trivial, trivial, trivial⟩

theorem a92087 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2302.g92087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2302.g92088 ⟨a92087, trivial, a92086, trivial⟩

theorem a92089 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92089 ⟨trivial, trivial, trivial⟩

theorem a92090 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2302.g92090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92091 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2302.g92091 ⟨trivial, trivial, trivial, trivial, trivial, a92090, trivial⟩

theorem a92092 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2302.g92092 ⟨a92091, trivial, a92089, trivial, trivial, a92088, trivial⟩

theorem a92093 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2302.g92093 ⟨a92092, a92085, trivial, trivial⟩

theorem a92094 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92094 ⟨trivial, a92093, trivial⟩

theorem a92095 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2302.g92095 ⟨trivial, trivial, trivial, trivial⟩

theorem a92096 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92096 ⟨trivial, trivial, trivial⟩

theorem a92097 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2302.g92097 ⟨trivial, a92096, trivial, a92095, trivial⟩

theorem a92098 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2302.g92098 ⟨a92097, a92094, a92082, trivial⟩

theorem a92099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92099 ⟨trivial, trivial, trivial⟩

theorem a92100 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92100 ⟨trivial, a92099, trivial⟩

theorem a92101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92101 ⟨trivial, a92100, trivial⟩

theorem a92102 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2302.g92102 ⟨trivial, trivial, trivial⟩

theorem a92103 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92103 ⟨trivial, a92102, trivial⟩

theorem a92104 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2302.g92104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2302.g92105 ⟨a92104, a92103, trivial, a92101, trivial⟩

theorem a92106 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2302.g92106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2302.g92107 ⟨a92106, trivial, trivial, trivial, trivial, trivial⟩

theorem a92108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92108 ⟨trivial, a92107, trivial⟩

theorem a92109 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92109 ⟨trivial, a92108, trivial⟩

theorem a92110 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2302.g92110 ⟨trivial, a92109, trivial⟩

theorem a92111 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2302.g92111 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92112 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2302.g92112 ⟨a92111, trivial, trivial, trivial, a92110, trivial⟩

theorem a92113 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2302.g92113 ⟨a92112, a92105, trivial⟩

theorem a92114 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2302.g92114 ⟨trivial, trivial, trivial, trivial⟩

theorem a92115 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2302.g92115 ⟨trivial, trivial, trivial, trivial⟩

theorem a92116 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2302.g92116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92115, trivial⟩

theorem a92117 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2302.g92117 ⟨a92116, a92114, trivial, trivial, trivial, trivial⟩

theorem a92118 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2302.g92118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2302.g92119 ⟨a92118, trivial, trivial, trivial, trivial, trivial⟩

theorem a92120 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92120 ⟨trivial, a92119, trivial⟩

theorem a92121 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2303.g92121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92122 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2303.g92122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92121, trivial⟩

theorem a92123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2303.g92123 ⟨a92122, a92120, trivial, a92117, trivial⟩

theorem a92124 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2303.g92124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92125 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92125 ⟨trivial, a92124, trivial⟩

theorem a92126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2303.g92126 ⟨trivial, a92125, trivial, trivial, trivial, trivial⟩

theorem a92127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2303.g92127 ⟨trivial, trivial, trivial, trivial, a92126, trivial⟩

theorem a92128 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2303.g92128 ⟨a92127, a92123, trivial⟩

theorem a92129 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2303.g92129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92130 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92130 ⟨trivial, a92129, trivial⟩

theorem a92131 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2303.g92131 ⟨trivial, a92130, trivial, trivial, trivial, trivial⟩

theorem a92132 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2303.g92132 ⟨trivial, trivial, trivial⟩

theorem a92133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2303.g92133 ⟨trivial, a92132, trivial, trivial, trivial, trivial⟩

theorem a92134 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92134 ⟨trivial, a92133, trivial⟩

theorem a92135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2303.g92135 ⟨trivial, a92134, a92131, trivial⟩

theorem a92136 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2303.g92136 ⟨trivial, trivial, trivial, trivial⟩

theorem a92137 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92137 ⟨trivial, a92136, trivial⟩

theorem a92138 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2303.g92138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92139 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2303.g92139 ⟨a92138, a92137, trivial, trivial, trivial, a92135, trivial⟩

theorem a92140 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2303.g92140 ⟨a92139, trivial, a92128, trivial⟩

theorem a92141 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2303.g92141 ⟨trivial, trivial, trivial, trivial⟩

theorem a92142 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2303.g92142 ⟨trivial, trivial, trivial, a92141, trivial⟩

theorem a92143 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2303.g92143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92144 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2303.g92144 ⟨a92143, a92142, trivial⟩

theorem a92145 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2303.g92145 ⟨trivial, trivial, trivial⟩

theorem a92146 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2303.g92146 ⟨trivial, trivial, trivial⟩

theorem a92147 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92147 ⟨trivial, a92146, trivial⟩

theorem a92148 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92148 ⟨trivial, a92147, trivial⟩

theorem a92149 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2303.g92149 ⟨trivial, trivial, trivial⟩

theorem a92150 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92150 ⟨trivial, a92149, trivial⟩

theorem a92151 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2303.g92151 ⟨trivial, a92150, a92148, a92145, trivial⟩

theorem a92152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2303.g92152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92153 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2303.g92153 ⟨trivial, trivial, trivial, a92152, trivial⟩

theorem a92154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2303.g92154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92155 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2303.g92155 ⟨a92154, a92153, trivial⟩

theorem a92156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2303.g92156 ⟨trivial, trivial, trivial, trivial⟩

theorem a92157 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2303.g92157 ⟨trivial, trivial, trivial, trivial, a92156, trivial⟩

theorem a92158 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2303.g92158 ⟨a92157, a92155, trivial⟩

theorem a92159 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2303.g92159 ⟨trivial, a92158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
