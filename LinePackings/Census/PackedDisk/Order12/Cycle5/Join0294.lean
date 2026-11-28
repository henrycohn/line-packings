module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1176
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1177
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1178
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1179
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0293

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47040 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1176.g47040 ⟨a47039, a47038, trivial, trivial, trivial, trivial, trivial⟩

theorem a47041 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1176.g47041 ⟨a47040, a47036, a47033, trivial⟩

theorem a47042 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47042 ⟨trivial, a47041, trivial⟩

theorem a47043 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1176.g47043 ⟨a47042, a47030, trivial⟩

theorem a47044 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1176.g47044 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47045 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47045 ⟨trivial, a47044, trivial⟩

theorem a47046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1176.g47046 ⟨trivial, a47045, trivial, trivial, trivial⟩

theorem a47047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47047 ⟨trivial, a47046, trivial⟩

theorem a47048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47048 ⟨a47047, trivial⟩

theorem a47049 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1176.g47049 ⟨trivial, a47048, trivial, trivial⟩

theorem a47050 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47050 ⟨a47049, trivial⟩

theorem a47051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47051 ⟨a47050, trivial⟩

theorem a47052 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1176.g47052 ⟨trivial, trivial, trivial⟩

theorem a47053 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47053 ⟨trivial, a47052, trivial⟩

theorem a47054 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1176.g47054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1176.g47055 ⟨a47054, a47053, trivial, trivial⟩

theorem a47056 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1176.g47056 ⟨a47055, a47051, trivial⟩

theorem a47057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1176.g47057 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47058 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1176.g47058 ⟨trivial, trivial, a47057, trivial⟩

theorem a47059 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1176.g47059 ⟨trivial, trivial, trivial, trivial⟩

theorem a47060 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47060 ⟨trivial, a47059, trivial⟩

theorem a47061 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1176.g47061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1176.g47062 ⟨a47061, a47060, trivial, trivial, trivial, a47058, trivial⟩

theorem a47063 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1176.g47063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47064 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1176.g47064 ⟨a47063, trivial, a47062, trivial⟩

theorem a47065 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47065 ⟨a47064, trivial⟩

theorem a47066 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47066 ⟨trivial, a47065, trivial⟩

theorem a47067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1176.g47067 ⟨trivial, trivial, trivial, trivial⟩

theorem a47068 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1176.g47068 ⟨trivial, trivial, trivial, trivial, trivial, a47067, trivial⟩

theorem a47069 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1176.g47069 ⟨trivial, trivial, a47068, trivial⟩

theorem a47070 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47070 ⟨a47069, trivial⟩

theorem a47071 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1176.g47071 ⟨trivial, a47070, trivial, trivial, trivial, trivial⟩

theorem a47072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1176.g47072 ⟨a47071, a47066, trivial, trivial, trivial⟩

theorem a47073 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1176.g47073 ⟨a47072, trivial, trivial⟩

theorem a47074 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1176.g47074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47075 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1176.g47075 ⟨trivial, trivial, trivial, a47074, trivial⟩

theorem a47076 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47076 ⟨trivial, a47075, trivial⟩

theorem a47077 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1176.g47077 ⟨trivial, a47076, trivial, trivial, trivial, trivial⟩

theorem a47078 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1176.g47078 ⟨a47077, trivial⟩

theorem a47079 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1176.g47079 ⟨trivial, a47078, trivial⟩

theorem a47080 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1177.g47080 ⟨trivial, a47079, trivial, trivial, trivial, trivial, trivial⟩

theorem a47081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1177.g47081 ⟨a47080, trivial, trivial, trivial⟩

theorem a47082 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1177.g47082 ⟨a47081, a47073, trivial⟩

theorem a47083 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1177.g47083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1177.g47084 ⟨a47083, trivial, trivial, trivial, trivial⟩

theorem a47085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1177.g47085 ⟨a47084, a47082, trivial⟩

theorem a47086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1177.g47086 ⟨trivial, trivial, trivial, trivial⟩

theorem a47087 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1177.g47087 ⟨trivial, trivial, trivial⟩

theorem a47088 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47088 ⟨trivial, a47087, trivial⟩

theorem a47089 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1177.g47089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47090 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1177.g47090 ⟨a47089, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47091 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1177.g47091 ⟨a47090, a47088, trivial, trivial, a47086, trivial⟩

theorem a47092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1177.g47092 ⟨a47091, a47085, trivial⟩

theorem a47093 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1177.g47093 ⟨trivial, trivial, trivial⟩

theorem a47094 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47094 ⟨trivial, a47093, trivial⟩

theorem a47095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1177.g47095 ⟨a47094, a47092, trivial⟩

theorem a47096 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1177.g47096 ⟨trivial, trivial, trivial, trivial⟩

theorem a47097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1177.g47097 ⟨trivial, a47096, trivial, trivial, trivial⟩

theorem a47098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1177.g47098 ⟨a47097, trivial, trivial⟩

theorem a47099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47099 ⟨trivial, a47098, trivial⟩

theorem a47100 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47100 ⟨trivial, a47099, trivial⟩

theorem a47101 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1177.g47101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47102 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1177.g47102 ⟨a47101, a47100, trivial⟩

theorem a47103 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1177.g47103 ⟨trivial, trivial, trivial, trivial⟩

theorem a47104 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1177.g47104 ⟨trivial, a47103, trivial, trivial, trivial⟩

theorem a47105 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1177.g47105 ⟨a47104, trivial, trivial⟩

theorem a47106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47106 ⟨trivial, a47105, trivial⟩

theorem a47107 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47107 ⟨trivial, a47106, trivial⟩

theorem a47108 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1177.g47108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1177.g47109 ⟨a47108, trivial, trivial, trivial⟩

theorem a47110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47110 ⟨trivial, a47109, trivial⟩

theorem a47111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47111 ⟨trivial, a47110, trivial⟩

theorem a47112 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47112 ⟨trivial, a47111, trivial⟩

theorem a47113 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1177.g47113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47114 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1177.g47114 ⟨a47113, a47112, a47107, trivial⟩

theorem a47115 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47115 ⟨trivial, a47114, trivial⟩

theorem a47116 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1177.g47116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47117 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1177.g47117 ⟨trivial, a47116, trivial⟩

theorem a47118 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1177.g47118 ⟨trivial, a47117, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47119 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1177.g47119 ⟨a47118, a47115, trivial, trivial, trivial, a47102, trivial⟩

theorem a47120 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1178.g47120 ⟨a47119, a47095, a47056, trivial⟩

theorem a47121 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1178.g47121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47122 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1178.g47122 ⟨a47121, trivial, trivial⟩

theorem a47123 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1178.g47123 ⟨trivial, trivial, a47122, trivial⟩

theorem a47124 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1178.g47124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47125 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1178.g47125 ⟨trivial, trivial, a47124, trivial⟩

theorem a47126 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1178.g47126 ⟨a47125, trivial⟩

theorem a47127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1178.g47127 ⟨trivial, a47126, trivial, trivial, trivial⟩

theorem a47128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1178.g47128 ⟨a47127, trivial, trivial⟩

theorem a47129 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1178.g47129 ⟨a47128, trivial⟩

theorem a47130 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1178.g47130 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1178.g47131 ⟨a47130, trivial, trivial⟩

theorem a47132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1178.g47132 ⟨a47131, a47129, trivial⟩

theorem a47133 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1178.g47133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47134 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1178.g47134 ⟨a47133, trivial, trivial, trivial, trivial, trivial⟩

theorem a47135 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1178.g47135 ⟨a47134, a47132, trivial⟩

theorem a47136 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1178.g47136 ⟨trivial, trivial, trivial⟩

theorem a47137 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1178.g47137 ⟨trivial, a47136, trivial, trivial, trivial⟩

theorem a47138 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1178.g47138 ⟨a47137, trivial⟩

theorem a47139 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47139 ⟨trivial, a47138, trivial⟩

theorem a47140 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1178.g47140 ⟨trivial, a47139, trivial, trivial, trivial, trivial, trivial⟩

theorem a47141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1178.g47141 ⟨a47140, trivial, trivial, trivial⟩

theorem a47142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1178.g47142 ⟨a47141, trivial, trivial⟩

theorem a47143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47143 ⟨trivial, a47142, trivial⟩

theorem a47144 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1178.g47144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1178.g47145 ⟨a47144, trivial, trivial, trivial, trivial, trivial⟩

theorem a47146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1178.g47146 ⟨a47145, a47143, trivial⟩

theorem a47147 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47147 ⟨trivial, a47146, trivial⟩

theorem a47148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1178.g47148 ⟨trivial, trivial, trivial, trivial⟩

theorem a47149 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1178.g47149 ⟨trivial, trivial, trivial⟩

theorem a47150 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47150 ⟨trivial, a47149, trivial⟩

theorem a47151 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1178.g47151 ⟨trivial, a47150, trivial, trivial⟩

theorem a47152 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1178.g47152 ⟨trivial, trivial, trivial⟩

theorem a47153 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1178.g47153 ⟨trivial, trivial, a47152, trivial⟩

theorem a47154 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47154 ⟨trivial, a47153, trivial⟩

theorem a47155 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1178.g47155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47156 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1178.g47156 ⟨a47155, a47154, a47151, trivial, trivial, a47148, trivial⟩

theorem a47157 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1178.g47157 ⟨a47156, a47147, a47135, trivial⟩

theorem a47158 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1178.g47158 ⟨trivial, a47157, trivial⟩

theorem a47159 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1178.g47159 ⟨trivial, trivial, trivial⟩

theorem a47160 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1179.g47160 ⟨trivial, trivial, trivial⟩

theorem a47161 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47161 ⟨trivial, a47160, trivial⟩

theorem a47162 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1179.g47162 ⟨trivial, a47161, trivial, trivial, trivial⟩

theorem a47163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1179.g47163 ⟨trivial, trivial, trivial⟩

theorem a47164 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47164 ⟨trivial, a47163, trivial⟩

theorem a47165 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1179.g47165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47166 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1179.g47166 ⟨a47165, a47164, a47162, a47159, trivial⟩

theorem a47167 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1179.g47167 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47168 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1179.g47168 ⟨trivial, trivial, trivial, trivial⟩

theorem a47169 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1179.g47169 ⟨trivial, trivial, a47168, trivial⟩

theorem a47170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1179.g47170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1179.g47171 ⟨trivial, trivial, a47170, trivial⟩

theorem a47172 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47172 ⟨trivial, a47171, trivial⟩

theorem a47173 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47173 ⟨trivial, a47172, trivial⟩

theorem a47174 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47174 ⟨trivial, a47173, trivial⟩

theorem a47175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1179.g47175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47176 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1179.g47176 ⟨a47175, a47174, trivial, trivial⟩

theorem a47177 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1179.g47177 ⟨trivial, trivial, trivial⟩

theorem a47178 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1179.g47178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1179.g47179 ⟨a47178, trivial, a47177, trivial⟩

theorem a47180 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47180 ⟨trivial, a47179, trivial⟩

theorem a47181 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1179.g47181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47182 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47182 ⟨trivial, a47181, trivial⟩

theorem a47183 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1179.g47183 ⟨trivial, a47182, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47184 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1179.g47184 ⟨a47183, a47180, trivial, a47176, trivial⟩

theorem a47185 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47185 ⟨trivial, a47184, trivial⟩

theorem a47186 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1179.g47186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47187 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1179.g47187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47188 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47188 ⟨trivial, a47187, trivial⟩

theorem a47189 : GoodAt (mkPar 12 5) tab12 [10, 7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 11 2047 Block1179.g47189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47190 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 11 510 Block1179.g47190 ⟨a47189, a47188, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a47186, trivial⟩

theorem a47191 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block1179.g47191 ⟨a47190, a47185, a47169, trivial, a47167, trivial, trivial, a47166, trivial⟩

theorem a47192 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1179.g47192 ⟨a47191, a47158, a47123, a47120, trivial⟩

theorem a47193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1179.g47193 ⟨trivial, trivial, trivial⟩

theorem a47194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1179.g47194 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47195 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1179.g47195 ⟨a47194, a47193, trivial⟩

theorem a47196 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1179.g47196 ⟨trivial, trivial, trivial⟩

theorem a47197 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1179.g47197 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1179.g47198 ⟨a47197, a47196, trivial⟩

theorem a47199 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1179.g47199 ⟨trivial, a47198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
