module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1000
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1001
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1002
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1003
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0249

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40000 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40000 ⟨trivial, a39999, trivial⟩

theorem a40001 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40001 ⟨trivial, a40000, trivial⟩

theorem a40002 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1000.g40002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40003 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1000.g40003 ⟨trivial, trivial, a40002, trivial⟩

theorem a40004 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40004 ⟨trivial, a40003, trivial⟩

theorem a40005 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1000.g40005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40006 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1000.g40006 ⟨a40005, a40004, a40001, trivial, trivial, trivial, a39998, trivial⟩

theorem a40007 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1000.g40007 ⟨a40006, a39997, trivial, trivial⟩

theorem a40008 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40008 ⟨trivial, a40007, trivial⟩

theorem a40009 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40009 ⟨trivial, trivial, trivial, trivial⟩

theorem a40010 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1000.g40010 ⟨a40009, a40008, a39992, trivial⟩

theorem a40011 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40011 ⟨trivial, trivial, trivial, trivial⟩

theorem a40012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40012 ⟨trivial, trivial, trivial, trivial⟩

theorem a40013 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40013 ⟨trivial, a40012, trivial⟩

theorem a40014 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1000.g40014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40015 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1000.g40015 ⟨a40014, a40013, a40011, trivial, trivial⟩

theorem a40016 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40016 ⟨trivial, trivial, trivial, trivial⟩

theorem a40017 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1000.g40017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40018 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40018 ⟨trivial, trivial, trivial, trivial⟩

theorem a40019 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40019 ⟨trivial, a40018, trivial⟩

theorem a40020 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1000.g40020 ⟨trivial, a40019, trivial, trivial, trivial⟩

theorem a40021 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40021 ⟨trivial, a40020, trivial⟩

theorem a40022 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1000.g40022 ⟨trivial, a40021, a40017, trivial⟩

theorem a40023 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40023 ⟨trivial, trivial, trivial, trivial⟩

theorem a40024 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1000.g40024 ⟨trivial, a40023, trivial, trivial⟩

theorem a40025 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40025 ⟨trivial, a40024, trivial⟩

theorem a40026 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1000.g40026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40027 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1000.g40027 ⟨a40026, a40025, a40022, a40016, trivial, trivial, a40015, trivial⟩

theorem a40028 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1000.g40028 ⟨a40027, a40010, a39982, trivial⟩

theorem a40029 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40029 ⟨trivial, trivial, trivial, trivial⟩

theorem a40030 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1000.g40030 ⟨trivial, a40029, trivial, trivial⟩

theorem a40031 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1000.g40031 ⟨trivial, a40030, trivial⟩

theorem a40032 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1000.g40032 ⟨a40031, a40028, trivial⟩

theorem a40033 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40033 ⟨trivial, trivial, trivial, trivial⟩

theorem a40034 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1000.g40034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40035 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1000.g40035 ⟨trivial, trivial, a40034, trivial, trivial⟩

theorem a40036 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1000.g40036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40037 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1000.g40037 ⟨a40036, a40035, a40033, trivial⟩

theorem a40038 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1000.g40038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40039 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1000.g40039 ⟨trivial, trivial, trivial, trivial⟩

theorem a40040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1001.g40040 ⟨trivial, trivial, trivial, trivial⟩

theorem a40041 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40042 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1001.g40042 ⟨a40041, a40040, trivial, trivial⟩

theorem a40043 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1001.g40043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40044 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1001.g40044 ⟨trivial, trivial, trivial, trivial⟩

theorem a40045 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40046 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1001.g40046 ⟨a40045, a40044, trivial, trivial⟩

theorem a40047 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1001.g40047 ⟨trivial, a40046, trivial⟩

theorem a40048 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40049 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1001.g40049 ⟨a40048, a40047, a40043, a40042, trivial⟩

theorem a40050 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1001.g40050 ⟨trivial, a40049, trivial⟩

theorem a40051 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40052 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1001.g40052 ⟨a40051, a40050, a40039, a40038, trivial, trivial, a40037, trivial⟩

theorem a40053 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1001.g40053 ⟨a40052, a40032, a39964, a39952, trivial⟩

theorem a40054 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1001.g40054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40055 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1001.g40055 ⟨trivial, trivial, trivial⟩

theorem a40056 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1001.g40056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1001.g40057 ⟨a40056, trivial, a40055, trivial⟩

theorem a40058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1001.g40058 ⟨trivial, trivial, trivial, trivial⟩

theorem a40059 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1001.g40059 ⟨trivial, a40058, trivial⟩

theorem a40060 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1001.g40060 ⟨a40059, trivial⟩

theorem a40061 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1001.g40061 ⟨trivial, trivial, trivial, trivial⟩

theorem a40062 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1001.g40062 ⟨trivial, trivial, trivial⟩

theorem a40063 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1001.g40063 ⟨trivial, a40062, a40061, trivial⟩

theorem a40064 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1001.g40064 ⟨a40063, a40060, a40057, trivial⟩

theorem a40065 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40066 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1001.g40066 ⟨a40065, trivial, trivial, trivial⟩

theorem a40067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1001.g40067 ⟨trivial, trivial, a40066, trivial⟩

theorem a40068 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1001.g40068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1001.g40069 ⟨a40068, a40067, trivial⟩

theorem a40070 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1001.g40070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40071 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1001.g40071 ⟨trivial, trivial, trivial, trivial⟩

theorem a40072 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1001.g40072 ⟨trivial, a40071, trivial⟩

theorem a40073 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1001.g40073 ⟨trivial, a40072, trivial, trivial⟩

theorem a40074 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40075 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block1001.g40075 ⟨a40074, a40073, a40070, trivial, trivial, trivial⟩

theorem a40076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1001.g40076 ⟨a40075, a40069, trivial, trivial⟩

theorem a40077 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1001.g40077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1001.g40078 ⟨a40077, trivial, trivial, trivial⟩

theorem a40079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1001.g40079 ⟨trivial, a40078, trivial⟩

theorem a40080 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40080 ⟨trivial, a40079, trivial⟩

theorem a40081 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1002.g40081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1002.g40082 ⟨a40081, a40080, trivial, trivial⟩

theorem a40083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1002.g40083 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40084 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1002.g40084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1002.g40085 ⟨a40084, trivial, a40083, trivial⟩

theorem a40086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40086 ⟨trivial, a40085, trivial⟩

theorem a40087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40087 ⟨trivial, a40086, trivial⟩

theorem a40088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1002.g40088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40089 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1002.g40089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40090 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40090 ⟨trivial, a40089, trivial⟩

theorem a40091 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40091 ⟨trivial, a40090, trivial⟩

theorem a40092 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40092 ⟨trivial, trivial, trivial, trivial⟩

theorem a40093 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40093 ⟨trivial, a40092, trivial⟩

theorem a40094 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1002.g40094 ⟨trivial, a40093, a40091, trivial, trivial, trivial, a40088, trivial⟩

theorem a40095 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1002.g40095 ⟨a40094, a40087, trivial, trivial⟩

theorem a40096 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40096 ⟨trivial, a40095, trivial⟩

theorem a40097 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40097 ⟨trivial, trivial, trivial, trivial⟩

theorem a40098 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1002.g40098 ⟨a40097, a40096, a40082, trivial⟩

theorem a40099 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40099 ⟨trivial, trivial, trivial, trivial⟩

theorem a40100 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1002.g40100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40101 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40101 ⟨trivial, trivial, trivial, trivial⟩

theorem a40102 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40102 ⟨trivial, a40101, trivial⟩

theorem a40103 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1002.g40103 ⟨trivial, a40102, trivial, trivial, trivial⟩

theorem a40104 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40104 ⟨trivial, a40103, trivial⟩

theorem a40105 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1002.g40105 ⟨trivial, a40104, a40100, trivial⟩

theorem a40106 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40106 ⟨trivial, trivial, trivial, trivial⟩

theorem a40107 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1002.g40107 ⟨trivial, a40106, trivial, trivial⟩

theorem a40108 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40108 ⟨trivial, a40107, trivial⟩

theorem a40109 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1002.g40109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40110 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1002.g40110 ⟨a40109, a40108, a40105, trivial, trivial, trivial, a40099, trivial⟩

theorem a40111 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1002.g40111 ⟨a40110, a40098, a40076, trivial⟩

theorem a40112 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1002.g40112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40113 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1002.g40113 ⟨a40112, trivial, trivial, trivial⟩

theorem a40114 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40114 ⟨trivial, a40113, trivial⟩

theorem a40115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1002.g40115 ⟨trivial, a40114, trivial⟩

theorem a40116 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1002.g40116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40117 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1002.g40117 ⟨a40116, a40115, trivial, trivial⟩

theorem a40118 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1002.g40118 ⟨trivial, trivial, trivial, trivial⟩

theorem a40119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1002.g40119 ⟨a40118, trivial⟩

theorem a40120 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40120 ⟨trivial, a40119, trivial⟩

theorem a40121 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1003.g40121 ⟨trivial, a40120, trivial, trivial⟩

theorem a40122 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1003.g40122 ⟨a40121, trivial⟩

theorem a40123 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40124 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1003.g40124 ⟨trivial, trivial, trivial, trivial, trivial, a40123, trivial⟩

theorem a40125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1003.g40125 ⟨a40124, a40122, a40117, trivial⟩

theorem a40126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40127 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1003.g40127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40128 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1003.g40128 ⟨a40127, trivial, a40126, trivial⟩

theorem a40129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40129 ⟨trivial, a40128, trivial⟩

theorem a40130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40130 ⟨trivial, a40129, trivial⟩

theorem a40131 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1003.g40131 ⟨trivial, trivial, trivial, trivial⟩

theorem a40132 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40133 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40133 ⟨trivial, a40132, trivial⟩

theorem a40134 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40134 ⟨trivial, a40133, trivial⟩

theorem a40135 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1003.g40135 ⟨trivial, trivial, trivial, trivial⟩

theorem a40136 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40136 ⟨trivial, a40135, trivial⟩

theorem a40137 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1003.g40137 ⟨trivial, a40136, a40134, trivial, trivial, trivial, a40131, trivial⟩

theorem a40138 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1003.g40138 ⟨a40137, a40130, trivial, trivial⟩

theorem a40139 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1003.g40139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1003.g40140 ⟨a40139, trivial, trivial, trivial⟩

theorem a40141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40141 ⟨trivial, a40140, trivial⟩

theorem a40142 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40142 ⟨trivial, a40141, trivial⟩

theorem a40143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40144 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40145 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40145 ⟨trivial, a40144, trivial⟩

theorem a40146 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40146 ⟨trivial, a40145, trivial⟩

theorem a40147 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1003.g40147 ⟨trivial, trivial, a40146, trivial, trivial, trivial, a40143, trivial⟩

theorem a40148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1003.g40148 ⟨a40147, a40142, trivial, trivial⟩

theorem a40149 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40149 ⟨trivial, a40148, trivial⟩

theorem a40150 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1003.g40150 ⟨trivial, trivial, trivial, trivial⟩

theorem a40151 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40151 ⟨trivial, a40150, trivial⟩

theorem a40152 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1003.g40152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40153 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1003.g40153 ⟨a40152, a40151, trivial, trivial, trivial⟩

theorem a40154 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1003.g40154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40155 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40155 ⟨trivial, a40154, trivial⟩

theorem a40156 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40156 ⟨trivial, a40155, trivial⟩

theorem a40157 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1003.g40157 ⟨trivial, trivial, trivial, trivial⟩

theorem a40158 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1003.g40158 ⟨trivial, a40157, trivial⟩

theorem a40159 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1003.g40159 ⟨trivial, a40158, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
