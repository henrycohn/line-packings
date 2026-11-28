module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1300
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1301
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1302
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1303
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0324

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52000 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1300.g52000 ⟨a51999, trivial, trivial⟩

theorem a52001 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52001 ⟨trivial, a52000, trivial⟩

theorem a52002 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 16 Block1300.g52002 ⟨trivial, a52001, a51998, a51995, a51991, trivial⟩

theorem a52003 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1300.g52003 ⟨trivial, trivial, trivial⟩

theorem a52004 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1300.g52004 ⟨trivial, trivial, a52003, trivial⟩

theorem a52005 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1300.g52005 ⟨a52004, trivial⟩

theorem a52006 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1300.g52006 ⟨trivial, trivial, trivial⟩

theorem a52007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52008 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1300.g52008 ⟨a52007, a52006, trivial⟩

theorem a52009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52009 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1300.g52010 ⟨a52009, trivial, trivial⟩

theorem a52011 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52011 ⟨trivial, a52010, trivial⟩

theorem a52012 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1300.g52012 ⟨trivial, trivial, trivial, trivial⟩

theorem a52013 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52013 ⟨trivial, a52012, trivial⟩

theorem a52014 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1300.g52014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52015 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1300.g52015 ⟨a52014, a52013, trivial, trivial, trivial, trivial, trivial⟩

theorem a52016 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1300.g52016 ⟨a52015, a52011, a52008, trivial⟩

theorem a52017 : GoodAt (mkPar 12 5) tab12 [2, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1300.g52017 ⟨trivial, trivial, trivial, trivial⟩

theorem a52018 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1300.g52018 ⟨a52017, trivial, a52016, trivial⟩

theorem a52019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52020 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52020 ⟨trivial, a52019, trivial⟩

theorem a52021 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1300.g52021 ⟨trivial, a52020, trivial, trivial, trivial, trivial⟩

theorem a52022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52022 ⟨trivial, a52021, trivial⟩

theorem a52023 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1300.g52023 ⟨a52022, trivial⟩

theorem a52024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1300.g52024 ⟨trivial, a52023, trivial, trivial, trivial⟩

theorem a52025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1300.g52025 ⟨a52024, trivial⟩

theorem a52026 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1300.g52026 ⟨a52025, trivial⟩

theorem a52027 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1300.g52027 ⟨trivial, trivial, trivial⟩

theorem a52028 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52028 ⟨trivial, a52027, trivial⟩

theorem a52029 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1300.g52030 ⟨a52029, a52028, trivial, trivial⟩

theorem a52031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1300.g52031 ⟨a52030, a52026, trivial⟩

theorem a52032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1300.g52032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52033 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52033 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1300.g52034 ⟨a52033, a52032, trivial⟩

theorem a52035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1300.g52035 ⟨a52034, trivial⟩

theorem a52036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52036 ⟨trivial, a52035, trivial⟩

theorem a52037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52037 ⟨trivial, a52036, trivial⟩

theorem a52038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1300.g52038 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52039 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1300.g52039 ⟨trivial, a52038, trivial⟩

theorem a52040 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1301.g52040 ⟨a52039, trivial⟩

theorem a52041 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52041 ⟨trivial, a52040, trivial⟩

theorem a52042 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1301.g52042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52043 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52043 ⟨trivial, a52042, trivial⟩

theorem a52044 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1301.g52044 ⟨a52043, trivial⟩

theorem a52045 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1301.g52045 ⟨trivial, a52044, trivial, trivial, trivial, trivial⟩

theorem a52046 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1301.g52046 ⟨a52045, a52041, trivial, trivial, trivial⟩

theorem a52047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1301.g52047 ⟨a52046, a52037, trivial, trivial⟩

theorem a52048 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1301.g52048 ⟨trivial, trivial, trivial, trivial⟩

theorem a52049 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52049 ⟨trivial, a52048, trivial⟩

theorem a52050 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1301.g52050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1301.g52051 ⟨a52050, a52049, trivial, trivial, trivial, trivial⟩

theorem a52052 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1301.g52052 ⟨a52051, trivial⟩

theorem a52053 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52053 ⟨trivial, a52052, trivial⟩

theorem a52054 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52054 ⟨trivial, a52053, trivial⟩

theorem a52055 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1301.g52055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52056 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1301.g52056 ⟨a52055, trivial⟩

theorem a52057 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52057 ⟨trivial, a52056, trivial⟩

theorem a52058 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1301.g52058 ⟨trivial, a52057, trivial, trivial, trivial, trivial, trivial⟩

theorem a52059 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1301.g52059 ⟨a52058, a52054, trivial, trivial, trivial⟩

theorem a52060 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1301.g52060 ⟨a52059, a52047, trivial⟩

theorem a52061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1301.g52061 ⟨trivial, trivial, trivial⟩

theorem a52062 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1301.g52062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52063 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52063 ⟨trivial, a52062, trivial⟩

theorem a52064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1301.g52064 ⟨trivial, a52063, trivial, trivial, trivial⟩

theorem a52065 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1301.g52065 ⟨a52064, trivial⟩

theorem a52066 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52066 ⟨trivial, a52065, trivial⟩

theorem a52067 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52067 ⟨trivial, a52066, trivial⟩

theorem a52068 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1301.g52068 ⟨trivial, trivial, a52067, trivial, trivial, trivial, trivial, trivial⟩

theorem a52069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1301.g52069 ⟨a52068, trivial, trivial, a52061, trivial⟩

theorem a52070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1301.g52070 ⟨a52069, a52060, trivial⟩

theorem a52071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1301.g52071 ⟨trivial, trivial, trivial, trivial⟩

theorem a52072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1301.g52072 ⟨trivial, trivial, trivial⟩

theorem a52073 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1301.g52073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52074 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1301.g52074 ⟨a52073, a52072, trivial, trivial, a52071, trivial⟩

theorem a52075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1301.g52075 ⟨a52074, a52070, trivial⟩

theorem a52076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1301.g52076 ⟨trivial, trivial, trivial⟩

theorem a52077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52077 ⟨trivial, a52076, trivial⟩

theorem a52078 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52078 ⟨trivial, a52077, trivial⟩

theorem a52079 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1301.g52079 ⟨trivial, a52078, trivial⟩

theorem a52080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1302.g52080 ⟨a52079, a52075, trivial⟩

theorem a52081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1302.g52081 ⟨trivial, trivial, trivial, trivial⟩

theorem a52082 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52082 ⟨trivial, a52081, trivial⟩

theorem a52083 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52083 ⟨trivial, a52082, trivial⟩

theorem a52084 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1302.g52084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52085 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1302.g52085 ⟨a52084, a52083, trivial⟩

theorem a52086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1302.g52086 ⟨trivial, trivial, trivial, trivial⟩

theorem a52087 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1302.g52087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1302.g52088 ⟨a52087, a52086, trivial⟩

theorem a52089 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1302.g52089 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52090 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1302.g52090 ⟨a52089, a52088, trivial⟩

theorem a52091 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1302.g52091 ⟨trivial, trivial, trivial⟩

theorem a52092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52092 ⟨trivial, a52091, trivial⟩

theorem a52093 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52093 ⟨trivial, a52092, trivial⟩

theorem a52094 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1302.g52094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52095 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1302.g52095 ⟨a52094, a52093, a52090, trivial⟩

theorem a52096 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52096 ⟨trivial, a52095, trivial⟩

theorem a52097 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1302.g52097 ⟨trivial, trivial, trivial, trivial⟩

theorem a52098 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1302.g52098 ⟨trivial, trivial, trivial, a52097, trivial⟩

theorem a52099 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52099 ⟨trivial, a52098, trivial⟩

theorem a52100 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1302.g52100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52101 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1302.g52101 ⟨a52100, a52099, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52102 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1302.g52102 ⟨a52101, a52096, trivial, trivial, trivial, a52085, trivial⟩

theorem a52103 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1302.g52103 ⟨a52102, a52080, a52031, trivial⟩

theorem a52104 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1302.g52104 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1302.g52105 ⟨a52104, trivial, trivial⟩

theorem a52106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1302.g52106 ⟨a52105, trivial, trivial⟩

theorem a52107 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52107 ⟨trivial, a52106, trivial⟩

theorem a52108 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1302.g52108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1302.g52109 ⟨a52108, a52107, trivial⟩

theorem a52110 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1302.g52110 ⟨trivial, trivial, a52109, trivial⟩

theorem a52111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1302.g52111 ⟨trivial, trivial, trivial, trivial⟩

theorem a52112 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1302.g52112 ⟨trivial, trivial, a52111, trivial⟩

theorem a52113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1302.g52113 ⟨a52112, trivial⟩

theorem a52114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1302.g52114 ⟨trivial, a52113, trivial⟩

theorem a52115 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1302.g52115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1302.g52116 ⟨a52115, a52114, trivial, trivial⟩

theorem a52117 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1302.g52117 ⟨a52116, trivial⟩

theorem a52118 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1302.g52118 ⟨trivial, trivial, trivial, trivial⟩

theorem a52119 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1302.g52119 ⟨trivial, trivial, a52118, trivial, trivial, trivial, trivial⟩

theorem a52120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1303.g52120 ⟨a52119, trivial, trivial⟩

theorem a52121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1303.g52121 ⟨a52120, a52117, trivial⟩

theorem a52122 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1303.g52122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52123 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1303.g52123 ⟨a52122, trivial, trivial, trivial, trivial, trivial⟩

theorem a52124 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1303.g52124 ⟨a52123, a52121, trivial⟩

theorem a52125 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1303.g52125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1303.g52126 ⟨a52125, trivial, trivial, trivial, trivial⟩

theorem a52127 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1303.g52127 ⟨a52126, trivial⟩

theorem a52128 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52128 ⟨trivial, a52127, trivial⟩

theorem a52129 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52129 ⟨trivial, a52128, trivial⟩

theorem a52130 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1303.g52130 ⟨trivial, trivial, trivial⟩

theorem a52131 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1303.g52131 ⟨trivial, a52130, trivial, trivial, trivial, trivial, trivial⟩

theorem a52132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1303.g52132 ⟨a52131, a52129, trivial, trivial, trivial⟩

theorem a52133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1303.g52133 ⟨a52132, trivial, trivial⟩

theorem a52134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1303.g52134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52135 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1303.g52135 ⟨a52134, trivial⟩

theorem a52136 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52136 ⟨trivial, a52135, trivial⟩

theorem a52137 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52137 ⟨trivial, a52136, trivial⟩

theorem a52138 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1303.g52138 ⟨trivial, trivial, a52137, trivial, trivial, trivial, trivial, trivial⟩

theorem a52139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1303.g52139 ⟨a52138, trivial, trivial, trivial, trivial⟩

theorem a52140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1303.g52140 ⟨a52139, a52133, trivial⟩

theorem a52141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1303.g52141 ⟨trivial, trivial, trivial, trivial⟩

theorem a52142 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1303.g52142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52143 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1303.g52143 ⟨a52142, trivial, trivial, trivial, a52141, trivial⟩

theorem a52144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1303.g52144 ⟨a52143, a52140, trivial⟩

theorem a52145 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52145 ⟨trivial, a52144, trivial⟩

theorem a52146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1303.g52146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52147 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1303.g52147 ⟨a52146, trivial, trivial⟩

theorem a52148 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52148 ⟨trivial, a52147, trivial⟩

theorem a52149 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1303.g52149 ⟨trivial, trivial, a52148, trivial⟩

theorem a52150 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1303.g52150 ⟨trivial, trivial, trivial⟩

theorem a52151 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52151 ⟨trivial, a52150, trivial⟩

theorem a52152 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1303.g52152 ⟨trivial, a52151, trivial, trivial⟩

theorem a52153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1303.g52153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1303.g52154 ⟨a52153, trivial, trivial⟩

theorem a52155 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52155 ⟨trivial, a52154, trivial⟩

theorem a52156 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1303.g52156 ⟨trivial, trivial, a52155, trivial⟩

theorem a52157 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1303.g52157 ⟨trivial, a52156, trivial⟩

theorem a52158 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1303.g52158 ⟨trivial, trivial, trivial, trivial⟩

theorem a52159 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1303.g52159 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
