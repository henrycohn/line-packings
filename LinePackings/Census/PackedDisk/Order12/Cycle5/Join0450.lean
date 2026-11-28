module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1800
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1801
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1802
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1803
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0449

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1800.g72000 ⟨trivial, trivial, trivial, trivial⟩

theorem a72001 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72001 ⟨trivial, a72000, trivial⟩

theorem a72002 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1800.g72002 ⟨trivial, a72001, trivial, trivial, trivial⟩

theorem a72003 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72003 ⟨trivial, a72002, trivial⟩

theorem a72004 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1800.g72004 ⟨trivial, a72003, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72005 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1800.g72005 ⟨a72004, a71999, trivial, a71991, trivial, trivial, a71984, trivial⟩

theorem a72006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1800.g72006 ⟨a72005, a71977, trivial, trivial, a71969, trivial⟩

theorem a72007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1800.g72007 ⟨a72006, a71958, trivial⟩

theorem a72008 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1800.g72008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72009 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1800.g72009 ⟨a72008, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1800.g72010 ⟨a72009, trivial, trivial, trivial⟩

theorem a72011 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72011 ⟨a72010, trivial, trivial⟩

theorem a72012 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1800.g72012 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1800.g72013 ⟨a72012, trivial, trivial, trivial⟩

theorem a72014 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1800.g72014 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72015 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72015 ⟨a72014, trivial, trivial⟩

theorem a72016 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72016 ⟨trivial, a72015, trivial⟩

theorem a72017 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1800.g72017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72018 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1800.g72018 ⟨a72017, a72016, trivial, trivial, a72013, trivial⟩

theorem a72019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1800.g72019 ⟨a72018, a72011, trivial⟩

theorem a72020 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72020 ⟨trivial, a72019, trivial⟩

theorem a72021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1800.g72021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72022 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72022 ⟨a72021, trivial, trivial⟩

theorem a72023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1800.g72023 ⟨trivial, trivial, trivial, trivial⟩

theorem a72024 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1800.g72024 ⟨trivial, trivial, trivial, trivial, a72023, trivial⟩

theorem a72025 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72025 ⟨a72024, trivial, trivial⟩

theorem a72026 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72026 ⟨trivial, a72025, trivial⟩

theorem a72027 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1800.g72027 ⟨trivial, trivial, trivial, trivial⟩

theorem a72028 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72028 ⟨trivial, a72027, trivial⟩

theorem a72029 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1800.g72029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72030 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1800.g72030 ⟨a72029, a72028, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1800.g72031 ⟨a72030, a72026, a72022, trivial⟩

theorem a72032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1800.g72032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72033 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72033 ⟨a72032, trivial, trivial⟩

theorem a72034 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1800.g72034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72035 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1800.g72035 ⟨a72034, trivial, trivial⟩

theorem a72036 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72036 ⟨trivial, a72035, trivial⟩

theorem a72037 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1800.g72037 ⟨trivial, trivial, trivial, trivial⟩

theorem a72038 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1800.g72038 ⟨trivial, a72037, trivial⟩

theorem a72039 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1800.g72039 ⟨trivial, a72038, trivial, trivial, trivial, trivial, trivial⟩

theorem a72040 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1801.g72040 ⟨a72039, a72036, a72033, trivial⟩

theorem a72041 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72041 ⟨trivial, a72040, trivial⟩

theorem a72042 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1801.g72042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72043 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1801.g72043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72044 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72044 ⟨trivial, a72043, trivial⟩

theorem a72045 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1801.g72045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72046 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1801.g72046 ⟨a72045, a72044, trivial, trivial, trivial, trivial, trivial, a72042, trivial⟩

theorem a72047 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1801.g72047 ⟨a72046, a72041, trivial, trivial, trivial, a72031, trivial⟩

theorem a72048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1801.g72048 ⟨a72047, a72020, a72007, trivial⟩

theorem a72049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1801.g72049 ⟨trivial, trivial, trivial⟩

theorem a72050 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72050 ⟨trivial, a72049, trivial⟩

theorem a72051 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1801.g72051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72052 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1801.g72052 ⟨a72051, a72050, trivial, trivial⟩

theorem a72053 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72053 ⟨trivial, a72052, trivial⟩

theorem a72054 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1801.g72054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72055 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1801.g72055 ⟨a72054, trivial⟩

theorem a72056 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1801.g72056 ⟨trivial, a72055, trivial, trivial, trivial, trivial⟩

theorem a72057 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1801.g72057 ⟨a72056, a72053, trivial, trivial, trivial, trivial⟩

theorem a72058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1801.g72058 ⟨a72057, trivial, trivial⟩

theorem a72059 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1801.g72059 ⟨a72058, trivial, trivial⟩

theorem a72060 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1801.g72060 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1801.g72061 ⟨a72060, trivial, trivial⟩

theorem a72062 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1801.g72062 ⟨trivial, trivial, trivial, trivial⟩

theorem a72063 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72063 ⟨trivial, a72062, trivial⟩

theorem a72064 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1801.g72064 ⟨trivial, a72063, trivial, trivial⟩

theorem a72065 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72065 ⟨trivial, a72064, trivial⟩

theorem a72066 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1801.g72066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72067 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1801.g72067 ⟨a72066, a72065, trivial, trivial, trivial, trivial, trivial⟩

theorem a72068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1801.g72068 ⟨a72067, trivial, trivial, a72061, trivial⟩

theorem a72069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1801.g72069 ⟨a72068, a72059, trivial⟩

theorem a72070 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1801.g72070 ⟨trivial, trivial, trivial⟩

theorem a72071 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1801.g72071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1801.g72072 ⟨a72071, a72070, trivial, trivial⟩

theorem a72073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1801.g72073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72074 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1801.g72074 ⟨a72073, trivial, trivial⟩

theorem a72075 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1801.g72075 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72076 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1801.g72076 ⟨a72075, a72074, trivial⟩

theorem a72077 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1801.g72077 ⟨trivial, a72076, trivial⟩

theorem a72078 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1801.g72078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72079 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1801.g72079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72080 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1802.g72080 ⟨a72079, trivial, trivial, trivial, trivial, a72078, trivial⟩

theorem a72081 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1802.g72081 ⟨a72080, a72077, trivial, trivial, a72072, trivial⟩

theorem a72082 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1802.g72082 ⟨a72081, a72069, trivial⟩

theorem a72083 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1802.g72083 ⟨a72082, trivial⟩

theorem a72084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1802.g72084 ⟨trivial, trivial, trivial⟩

theorem a72085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72085 ⟨trivial, a72084, trivial⟩

theorem a72086 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72086 ⟨trivial, a72085, trivial⟩

theorem a72087 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72087 ⟨trivial, a72086, trivial⟩

theorem a72088 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1802.g72088 ⟨trivial, trivial, trivial, trivial⟩

theorem a72089 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72089 ⟨trivial, a72088, trivial⟩

theorem a72090 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1802.g72090 ⟨trivial, a72089, trivial, trivial, trivial, trivial, trivial⟩

theorem a72091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1802.g72091 ⟨a72090, a72087, trivial, trivial⟩

theorem a72092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1802.g72092 ⟨a72091, trivial, trivial⟩

theorem a72093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1802.g72093 ⟨trivial, trivial, trivial⟩

theorem a72094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72094 ⟨trivial, a72093, trivial⟩

theorem a72095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1802.g72095 ⟨trivial, trivial, a72094, trivial⟩

theorem a72096 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1802.g72096 ⟨trivial, trivial, trivial⟩

theorem a72097 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72097 ⟨trivial, a72096, trivial⟩

theorem a72098 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1802.g72098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72099 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1802.g72099 ⟨a72098, a72097, trivial, trivial, a72095, trivial⟩

theorem a72100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1802.g72100 ⟨a72099, trivial, trivial⟩

theorem a72101 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72101 ⟨trivial, a72100, trivial⟩

theorem a72102 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1802.g72102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72103 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1802.g72103 ⟨a72102, trivial, trivial⟩

theorem a72104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1802.g72104 ⟨trivial, trivial, trivial⟩

theorem a72105 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72105 ⟨trivial, a72104, trivial⟩

theorem a72106 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72106 ⟨trivial, a72105, trivial⟩

theorem a72107 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72107 ⟨trivial, a72106, trivial⟩

theorem a72108 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1802.g72108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72109 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1802.g72109 ⟨a72108, a72107, trivial, trivial⟩

theorem a72110 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72110 ⟨trivial, a72109, trivial⟩

theorem a72111 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1802.g72111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72112 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1802.g72112 ⟨trivial, a72111, trivial⟩

theorem a72113 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1802.g72113 ⟨trivial, a72112, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72114 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1802.g72114 ⟨a72113, a72110, trivial, trivial, trivial, a72103, trivial⟩

theorem a72115 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1802.g72115 ⟨a72114, a72101, a72092, trivial⟩

theorem a72116 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1802.g72116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72117 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1802.g72117 ⟨a72116, trivial, trivial, trivial, trivial⟩

theorem a72118 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1802.g72118 ⟨a72117, trivial, trivial⟩

theorem a72119 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1802.g72119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72120 ⟨a72119, trivial, trivial⟩

theorem a72121 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72121 ⟨trivial, a72120, trivial⟩

theorem a72122 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1803.g72122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72123 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1803.g72123 ⟨a72122, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1803.g72124 ⟨a72123, a72121, a72118, trivial⟩

theorem a72125 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72125 ⟨trivial, a72124, trivial⟩

theorem a72126 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72127 ⟨a72126, trivial, trivial⟩

theorem a72128 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72128 ⟨trivial, a72127, trivial⟩

theorem a72129 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1803.g72129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72130 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1803.g72130 ⟨a72129, a72128, trivial, trivial, trivial⟩

theorem a72131 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72132 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1803.g72132 ⟨a72131, trivial, trivial, trivial⟩

theorem a72133 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72133 ⟨trivial, a72132, trivial⟩

theorem a72134 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1803.g72134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72135 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1803.g72135 ⟨a72134, a72133, trivial, trivial, trivial⟩

theorem a72136 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72136 ⟨trivial, a72135, trivial⟩

theorem a72137 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1803.g72137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72138 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1803.g72138 ⟨a72137, a72136, trivial, trivial, trivial, trivial, a72130, trivial⟩

theorem a72139 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1803.g72139 ⟨a72138, a72125, trivial, a72115, trivial⟩

theorem a72140 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72141 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72141 ⟨a72140, trivial, trivial⟩

theorem a72142 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72142 ⟨trivial, a72141, trivial⟩

theorem a72143 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72144 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1803.g72144 ⟨a72143, a72142, trivial, trivial, trivial⟩

theorem a72145 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72145 ⟨a72144, trivial, trivial⟩

theorem a72146 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1803.g72146 ⟨trivial, trivial, trivial⟩

theorem a72147 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1803.g72148 ⟨a72147, trivial, a72146, trivial⟩

theorem a72149 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1803.g72149 ⟨trivial, trivial, trivial, trivial⟩

theorem a72150 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72150 ⟨trivial, a72149, trivial⟩

theorem a72151 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72151 ⟨trivial, a72150, trivial⟩

theorem a72152 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1803.g72152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72153 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72153 ⟨a72152, trivial, trivial⟩

theorem a72154 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72154 ⟨trivial, a72153, trivial⟩

theorem a72155 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1803.g72155 ⟨trivial, trivial, trivial⟩

theorem a72156 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1803.g72156 ⟨trivial, trivial, a72155, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72157 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1803.g72157 ⟨a72156, a72154, a72151, trivial, trivial, a72148, trivial⟩

theorem a72158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1803.g72158 ⟨a72157, trivial, trivial⟩

theorem a72159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1803.g72159 ⟨trivial, a72158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
