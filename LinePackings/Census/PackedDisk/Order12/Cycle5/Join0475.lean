module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1900
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1901
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1902
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1903
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0474

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76000 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1900.g76000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76001 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1900.g76001 ⟨a76000, trivial, trivial, trivial⟩

theorem a76002 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1900.g76002 ⟨trivial, trivial, trivial, trivial⟩

theorem a76003 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76003 ⟨trivial, a76002, trivial⟩

theorem a76004 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1900.g76004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76005 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1900.g76005 ⟨a76004, a76003, a76001, trivial⟩

theorem a76006 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76006 ⟨trivial, a76005, trivial⟩

theorem a76007 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1900.g76007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76008 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1900.g76008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76009 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76009 ⟨trivial, a76008, trivial⟩

theorem a76010 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1900.g76010 ⟨trivial, a76009, trivial, trivial, trivial, trivial, trivial, trivial, a76007, trivial⟩

theorem a76011 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1900.g76011 ⟨a76010, a76006, trivial, trivial, trivial, a75999, trivial⟩

theorem a76012 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1900.g76012 ⟨a76011, a75993, a75981, trivial⟩

theorem a76013 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1900.g76013 ⟨trivial, trivial, trivial⟩

theorem a76014 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76014 ⟨trivial, a76013, trivial⟩

theorem a76015 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1900.g76015 ⟨trivial, trivial, trivial, trivial⟩

theorem a76016 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76016 ⟨trivial, a76015, trivial⟩

theorem a76017 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76017 ⟨trivial, a76016, trivial⟩

theorem a76018 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76018 ⟨trivial, a76017, trivial⟩

theorem a76019 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1900.g76019 ⟨trivial, trivial, trivial, trivial⟩

theorem a76020 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76020 ⟨trivial, a76019, trivial⟩

theorem a76021 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1900.g76021 ⟨trivial, a76020, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1900.g76022 ⟨a76021, a76018, trivial, trivial, trivial, trivial⟩

theorem a76023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1900.g76023 ⟨a76022, trivial, trivial, trivial⟩

theorem a76024 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1900.g76024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76025 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1900.g76025 ⟨a76024, trivial, trivial, trivial, trivial, trivial⟩

theorem a76026 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1900.g76026 ⟨a76025, a76023, trivial⟩

theorem a76027 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1900.g76027 ⟨trivial, trivial, trivial, trivial⟩

theorem a76028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1900.g76028 ⟨trivial, trivial, a76027, trivial⟩

theorem a76029 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1900.g76029 ⟨trivial, trivial, trivial⟩

theorem a76030 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76030 ⟨trivial, a76029, trivial⟩

theorem a76031 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1900.g76031 ⟨trivial, a76030, trivial, trivial, trivial⟩

theorem a76032 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1900.g76032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76033 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1900.g76033 ⟨a76032, a76031, trivial⟩

theorem a76034 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76034 ⟨trivial, a76033, trivial⟩

theorem a76035 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1900.g76035 ⟨trivial, trivial, trivial, trivial⟩

theorem a76036 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1900.g76036 ⟨trivial, a76035, trivial⟩

theorem a76037 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1900.g76037 ⟨trivial, a76036, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76038 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1900.g76038 ⟨a76037, a76034, trivial, trivial, a76028, trivial⟩

theorem a76039 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1900.g76039 ⟨a76038, a76026, trivial⟩

theorem a76040 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76040 ⟨trivial, a76039, trivial⟩

theorem a76041 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1901.g76041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1901.g76042 ⟨a76041, trivial, trivial, trivial⟩

theorem a76043 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1901.g76043 ⟨trivial, trivial, trivial⟩

theorem a76044 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1901.g76044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1901.g76045 ⟨a76044, a76043, trivial, trivial⟩

theorem a76046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76046 ⟨trivial, a76045, trivial⟩

theorem a76047 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1901.g76047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76048 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1901.g76048 ⟨a76047, a76046, a76042, trivial⟩

theorem a76049 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1901.g76049 ⟨trivial, trivial, trivial⟩

theorem a76050 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1901.g76050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76051 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1901.g76051 ⟨a76050, a76049, trivial, trivial⟩

theorem a76052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1901.g76052 ⟨trivial, trivial, trivial, trivial⟩

theorem a76053 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76053 ⟨trivial, a76052, trivial⟩

theorem a76054 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1901.g76054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76055 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1901.g76055 ⟨a76054, a76053, a76051, trivial⟩

theorem a76056 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76056 ⟨trivial, a76055, trivial⟩

theorem a76057 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1901.g76057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76058 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1901.g76058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76059 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76059 ⟨trivial, a76058, trivial⟩

theorem a76060 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1901.g76060 ⟨trivial, a76059, trivial, trivial, trivial, trivial, a76057, trivial⟩

theorem a76061 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1901.g76061 ⟨a76060, a76056, trivial, a76048, trivial⟩

theorem a76062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1901.g76062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1901.g76063 ⟨a76062, trivial⟩

theorem a76064 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76064 ⟨trivial, a76063, trivial⟩

theorem a76065 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76065 ⟨trivial, a76064, trivial⟩

theorem a76066 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76066 ⟨trivial, a76065, trivial⟩

theorem a76067 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1901.g76067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1901.g76068 ⟨a76067, trivial, trivial, trivial, trivial⟩

theorem a76069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76069 ⟨trivial, a76068, trivial⟩

theorem a76070 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1901.g76070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76071 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1901.g76071 ⟨a76070, a76069, trivial, trivial⟩

theorem a76072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1901.g76072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76073 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1901.g76073 ⟨a76072, a76071, trivial⟩

theorem a76074 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76074 ⟨trivial, a76073, trivial⟩

theorem a76075 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1901.g76075 ⟨trivial, a76074, trivial⟩

theorem a76076 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1901.g76076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1901.g76077 ⟨a76076, trivial, trivial, trivial⟩

theorem a76078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1901.g76078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76079 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1901.g76079 ⟨a76078, a76077, trivial⟩

theorem a76080 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1902.g76080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1902.g76081 ⟨a76080, trivial, trivial, trivial⟩

theorem a76082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76082 ⟨trivial, a76081, trivial⟩

theorem a76083 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76083 ⟨trivial, a76082, trivial⟩

theorem a76084 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1902.g76084 ⟨trivial, trivial, trivial, trivial⟩

theorem a76085 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76085 ⟨trivial, a76084, trivial⟩

theorem a76086 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1902.g76086 ⟨trivial, a76085, trivial, trivial, trivial, trivial, trivial⟩

theorem a76087 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1902.g76087 ⟨a76086, a76083, a76079, trivial⟩

theorem a76088 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76088 ⟨trivial, a76087, trivial⟩

theorem a76089 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1902.g76089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76090 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1902.g76090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76091 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76091 ⟨trivial, a76090, trivial⟩

theorem a76092 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1902.g76092 ⟨trivial, a76091, trivial, trivial, a76089, trivial⟩

theorem a76093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1902.g76093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76094 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76094 ⟨trivial, a76093, trivial⟩

theorem a76095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1902.g76095 ⟨trivial, a76094, trivial, trivial, trivial⟩

theorem a76096 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1902.g76096 ⟨a76095, trivial⟩

theorem a76097 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76097 ⟨trivial, a76096, trivial⟩

theorem a76098 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76098 ⟨trivial, a76097, trivial⟩

theorem a76099 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1902.g76099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76100 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76100 ⟨trivial, a76099, trivial⟩

theorem a76101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1902.g76101 ⟨trivial, a76100, trivial, trivial, trivial⟩

theorem a76102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1902.g76102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76103 ⟨trivial, a76102, trivial⟩

theorem a76104 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1902.g76104 ⟨trivial, a76103, a76101, trivial⟩

theorem a76105 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76105 ⟨trivial, a76104, trivial⟩

theorem a76106 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76106 ⟨trivial, a76105, trivial⟩

theorem a76107 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1902.g76107 ⟨trivial, trivial, trivial, trivial⟩

theorem a76108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1902.g76108 ⟨trivial, trivial, trivial, trivial⟩

theorem a76109 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76109 ⟨trivial, a76108, trivial⟩

theorem a76110 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1902.g76110 ⟨trivial, a76109, trivial, a76107, trivial⟩

theorem a76111 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76111 ⟨trivial, a76110, trivial⟩

theorem a76112 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1902.g76112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76113 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1902.g76113 ⟨a76112, a76111, a76106, a76098, trivial, trivial, trivial, a76092, trivial⟩

theorem a76114 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1902.g76114 ⟨a76113, a76088, a76075, a76066, trivial, trivial, a76061, trivial⟩

theorem a76115 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1902.g76115 ⟨a76114, a76040, a76014, trivial, a76012, trivial⟩

theorem a76116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1902.g76116 ⟨a76115, a75959, trivial⟩

theorem a76117 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1902.g76117 ⟨trivial, trivial, trivial⟩

theorem a76118 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1902.g76118 ⟨a76117, trivial⟩

theorem a76119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1902.g76119 ⟨trivial, a76118, trivial⟩

theorem a76120 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76120 ⟨trivial, a76119, trivial⟩

theorem a76121 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1903.g76121 ⟨trivial, trivial, trivial⟩

theorem a76122 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76122 ⟨a76121, trivial⟩

theorem a76123 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76123 ⟨trivial, a76122, trivial⟩

theorem a76124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1903.g76124 ⟨trivial, a76123, trivial, trivial⟩

theorem a76125 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76125 ⟨a76124, a76120, trivial⟩

theorem a76126 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1903.g76126 ⟨trivial, trivial, trivial⟩

theorem a76127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1903.g76127 ⟨trivial, a76126, trivial, trivial⟩

theorem a76128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76128 ⟨a76127, a76125, trivial⟩

theorem a76129 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1903.g76129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1903.g76130 ⟨a76129, trivial, trivial, trivial, trivial⟩

theorem a76131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76131 ⟨a76130, a76128, trivial⟩

theorem a76132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1903.g76132 ⟨trivial, trivial, trivial, trivial⟩

theorem a76133 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1903.g76133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76134 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1903.g76134 ⟨a76133, trivial, trivial, trivial, a76132, trivial⟩

theorem a76135 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76135 ⟨a76134, a76131, trivial⟩

theorem a76136 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1903.g76136 ⟨trivial, trivial, trivial⟩

theorem a76137 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76137 ⟨a76136, a76135, trivial⟩

theorem a76138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1903.g76138 ⟨a76137, a76116, trivial⟩

theorem a76139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1903.g76139 ⟨trivial, trivial, trivial⟩

theorem a76140 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76140 ⟨a76139, trivial⟩

theorem a76141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1903.g76141 ⟨trivial, trivial, trivial⟩

theorem a76142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76142 ⟨a76141, trivial⟩

theorem a76143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1903.g76143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76144 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76144 ⟨trivial, a76143, trivial⟩

theorem a76145 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76145 ⟨trivial, a76144, trivial⟩

theorem a76146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76146 ⟨trivial, a76145, trivial⟩

theorem a76147 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76147 ⟨a76146, trivial⟩

theorem a76148 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1903.g76148 ⟨a76147, a76142, a76140, trivial⟩

theorem a76149 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1903.g76149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76150 ⟨trivial, a76149, trivial⟩

theorem a76151 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76151 ⟨trivial, a76150, trivial⟩

theorem a76152 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76152 ⟨trivial, a76151, trivial⟩

theorem a76153 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76153 ⟨a76152, trivial⟩

theorem a76154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1903.g76154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76155 ⟨trivial, a76154, trivial⟩

theorem a76156 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76156 ⟨trivial, a76155, trivial⟩

theorem a76157 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1903.g76157 ⟨trivial, a76156, trivial⟩

theorem a76158 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1903.g76158 ⟨a76157, trivial⟩

theorem a76159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1903.g76159 ⟨a76158, a76153, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
