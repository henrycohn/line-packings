module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0276
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0277
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0278
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0279
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0068

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a11040 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0276.g11040 ⟨trivial, a11039, trivial, trivial, trivial, trivial⟩

theorem a11041 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0276.g11041 ⟨a11040, a11038, trivial, trivial⟩

theorem a11042 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0276.g11042 ⟨a11041, a11036, trivial⟩

theorem a11043 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0276.g11043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11044 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0276.g11044 ⟨a11043, trivial, trivial, trivial⟩

theorem a11045 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0276.g11045 ⟨trivial, trivial, trivial⟩

theorem a11046 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0276.g11046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11047 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0276.g11047 ⟨a11046, trivial, a11045, trivial⟩

theorem a11048 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11048 ⟨trivial, a11047, trivial⟩

theorem a11049 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0276.g11049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11050 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0276.g11050 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11051 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11051 ⟨trivial, a11050, trivial⟩

theorem a11052 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11052 ⟨trivial, a11051, trivial⟩

theorem a11053 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0276.g11053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11054 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11054 ⟨trivial, a11053, trivial⟩

theorem a11055 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0276.g11055 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11056 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0276.g11056 ⟨a11055, a11054, a11052, trivial, trivial, a11049, trivial⟩

theorem a11057 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0276.g11057 ⟨a11056, a11048, trivial, trivial, a11044, trivial⟩

theorem a11058 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0276.g11058 ⟨a11057, a11042, trivial⟩

theorem a11059 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0276.g11059 ⟨trivial, trivial, trivial, trivial⟩

theorem a11060 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0276.g11060 ⟨trivial, trivial, trivial, trivial⟩

theorem a11061 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11061 ⟨trivial, a11060, trivial⟩

theorem a11062 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0276.g11062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11063 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11063 ⟨trivial, a11062, trivial⟩

theorem a11064 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0276.g11064 ⟨trivial, a11063, trivial, trivial, trivial, trivial⟩

theorem a11065 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0276.g11065 ⟨a11064, a11061, a11059, trivial⟩

theorem a11066 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0276.g11066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11067 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0276.g11067 ⟨a11066, trivial, trivial, trivial⟩

theorem a11068 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11068 ⟨trivial, a11067, trivial⟩

theorem a11069 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0276.g11069 ⟨trivial, a11068, trivial, trivial⟩

theorem a11070 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11070 ⟨trivial, a11069, trivial⟩

theorem a11071 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0276.g11071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11072 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0276.g11072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11073 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11073 ⟨trivial, a11072, trivial⟩

theorem a11074 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0276.g11074 ⟨trivial, a11073, trivial, trivial, trivial⟩

theorem a11075 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0276.g11075 ⟨trivial, a11074, trivial⟩

theorem a11076 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0276.g11076 ⟨trivial, a11075, trivial, trivial, trivial, trivial, a11071, trivial⟩

theorem a11077 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0276.g11077 ⟨a11076, a11070, trivial, trivial, a11065, trivial⟩

theorem a11078 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0276.g11078 ⟨a11077, a11058, trivial⟩

theorem a11079 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0276.g11079 ⟨trivial, trivial, trivial⟩

theorem a11080 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11080 ⟨trivial, a11079, trivial⟩

theorem a11081 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0277.g11081 ⟨a11080, a11078, trivial⟩

theorem a11082 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0277.g11082 ⟨trivial, trivial, trivial⟩

theorem a11083 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11083 ⟨trivial, trivial, trivial, trivial⟩

theorem a11084 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11084 ⟨trivial, a11083, trivial⟩

theorem a11085 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0277.g11085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11086 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0277.g11086 ⟨a11085, a11084, trivial, trivial, trivial, trivial, trivial⟩

theorem a11087 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0277.g11087 ⟨a11086, a11082, trivial⟩

theorem a11088 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0277.g11088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11089 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0277.g11089 ⟨a11088, trivial, trivial⟩

theorem a11090 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11090 ⟨trivial, a11089, trivial⟩

theorem a11091 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11091 ⟨trivial, trivial, trivial, trivial⟩

theorem a11092 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11092 ⟨trivial, trivial, trivial, trivial⟩

theorem a11093 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11093 ⟨trivial, a11092, trivial⟩

theorem a11094 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0277.g11094 ⟨trivial, a11093, trivial, trivial, trivial, trivial, a11091, trivial⟩

theorem a11095 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0277.g11095 ⟨a11094, a11090, a11087, trivial⟩

theorem a11096 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0277.g11096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11097 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0277.g11097 ⟨a11096, trivial, trivial⟩

theorem a11098 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11098 ⟨trivial, trivial, trivial, trivial⟩

theorem a11099 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0277.g11099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11100 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0277.g11100 ⟨a11099, trivial, a11098, trivial⟩

theorem a11101 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11101 ⟨trivial, a11100, trivial⟩

theorem a11102 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0277.g11102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11103 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11103 ⟨trivial, a11102, trivial⟩

theorem a11104 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0277.g11104 ⟨trivial, a11103, trivial, trivial, trivial, trivial, trivial⟩

theorem a11105 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0277.g11105 ⟨a11104, a11101, a11097, trivial⟩

theorem a11106 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11106 ⟨trivial, trivial, trivial, trivial⟩

theorem a11107 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11107 ⟨trivial, a11106, trivial⟩

theorem a11108 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0277.g11108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11109 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0277.g11109 ⟨a11108, a11107, trivial, trivial⟩

theorem a11110 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11110 ⟨trivial, a11109, trivial⟩

theorem a11111 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0277.g11111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11112 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0277.g11112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11113 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11113 ⟨trivial, a11112, trivial⟩

theorem a11114 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0277.g11114 ⟨trivial, a11113, trivial, trivial, trivial, a11111, trivial⟩

theorem a11115 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0277.g11115 ⟨a11114, a11110, a11105, trivial⟩

theorem a11116 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11116 ⟨trivial, a11115, trivial⟩

theorem a11117 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11117 ⟨trivial, trivial, trivial, trivial⟩

theorem a11118 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0277.g11118 ⟨trivial, trivial, trivial, trivial⟩

theorem a11119 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0277.g11119 ⟨trivial, a11118, trivial⟩

theorem a11120 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0278.g11120 ⟨trivial, a11119, trivial, a11117, trivial⟩

theorem a11121 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0278.g11121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11122 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0278.g11122 ⟨trivial, trivial, trivial, trivial⟩

theorem a11123 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11123 ⟨trivial, a11122, trivial⟩

theorem a11124 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0278.g11124 ⟨trivial, a11123, trivial, trivial, trivial⟩

theorem a11125 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0278.g11125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11126 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11126 ⟨trivial, a11125, trivial⟩

theorem a11127 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0278.g11127 ⟨trivial, a11126, trivial, a11124, trivial⟩

theorem a11128 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11128 ⟨trivial, a11127, trivial⟩

theorem a11129 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0278.g11129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11130 : GoodAt (mkPar 10 4) tab10 [6, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0278.g11130 ⟨a11129, trivial⟩

theorem a11131 : GoodAt (mkPar 10 4) tab10 [7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0278.g11131 ⟨a11130, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11132 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 54 Block0278.g11132 ⟨a11131, a11128, trivial, trivial, a11121, trivial, trivial, a11120, trivial⟩

theorem a11133 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0278.g11133 ⟨a11132, a11116, trivial, trivial, trivial, a11095, trivial⟩

theorem a11134 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0278.g11134 ⟨a11133, a11081, a11034, trivial⟩

theorem a11135 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0278.g11135 ⟨trivial, trivial, trivial⟩

theorem a11136 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0278.g11136 ⟨trivial, trivial, trivial⟩

theorem a11137 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11137 ⟨trivial, a11136, trivial⟩

theorem a11138 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0278.g11138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11139 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0278.g11139 ⟨a11138, a11137, a11135, trivial⟩

theorem a11140 : GoodAt (mkPar 10 4) tab10 [1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11140 ⟨trivial, a11139, trivial⟩

theorem a11141 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0278.g11141 ⟨a11140, a11134, trivial⟩

theorem a11142 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0278.g11142 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11143 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0278.g11143 ⟨trivial, trivial, a11142, trivial⟩

theorem a11144 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11144 ⟨trivial, a11143, trivial⟩

theorem a11145 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0278.g11145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11146 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0278.g11146 ⟨a11145, a11144, trivial, trivial⟩

theorem a11147 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0278.g11147 ⟨a11146, trivial⟩

theorem a11148 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0278.g11148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11149 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0278.g11149 ⟨trivial, trivial, a11148, trivial⟩

theorem a11150 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0278.g11150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11151 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0278.g11151 ⟨a11150, a11149, trivial⟩

theorem a11152 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11152 ⟨trivial, a11151, trivial⟩

theorem a11153 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0278.g11153 ⟨trivial, trivial, trivial⟩

theorem a11154 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0278.g11154 ⟨trivial, trivial, trivial, trivial⟩

theorem a11155 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0278.g11155 ⟨trivial, a11154, trivial⟩

theorem a11156 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0278.g11156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11157 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0278.g11157 ⟨a11156, a11155, trivial, trivial, a11153, trivial⟩

theorem a11158 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0278.g11158 ⟨a11157, a11152, a11147, trivial⟩

theorem a11159 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0278.g11159 ⟨trivial, trivial, trivial⟩

theorem a11160 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0279.g11160 ⟨trivial, trivial, a11159, trivial⟩

theorem a11161 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11161 ⟨trivial, trivial, trivial, trivial⟩

theorem a11162 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11162 ⟨trivial, trivial, trivial, trivial⟩

theorem a11163 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0279.g11163 ⟨trivial, a11162, trivial, trivial, trivial⟩

theorem a11164 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0279.g11164 ⟨a11163, a11161, trivial⟩

theorem a11165 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0279.g11165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11166 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0279.g11166 ⟨a11165, trivial, trivial, trivial, trivial, trivial⟩

theorem a11167 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0279.g11167 ⟨a11166, a11164, trivial⟩

theorem a11168 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11168 ⟨trivial, trivial, trivial, trivial⟩

theorem a11169 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11169 ⟨trivial, a11168, trivial⟩

theorem a11170 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11170 ⟨trivial, a11169, trivial⟩

theorem a11171 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11171 ⟨trivial, trivial, trivial, trivial⟩

theorem a11172 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0279.g11172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11173 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0279.g11173 ⟨a11172, trivial, trivial, trivial, trivial, a11171, trivial⟩

theorem a11174 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0279.g11174 ⟨a11173, a11170, a11167, trivial⟩

theorem a11175 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11175 ⟨trivial, a11174, trivial⟩

theorem a11176 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0279.g11176 ⟨trivial, trivial, trivial⟩

theorem a11177 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0279.g11177 ⟨trivial, trivial, trivial, a11176, trivial⟩

theorem a11178 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11178 ⟨trivial, trivial, trivial, trivial⟩

theorem a11179 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11179 ⟨trivial, trivial, trivial, trivial⟩

theorem a11180 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11180 ⟨trivial, a11179, trivial⟩

theorem a11181 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0279.g11181 ⟨trivial, a11180, trivial, a11178, trivial⟩

theorem a11182 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11182 ⟨trivial, a11181, trivial⟩

theorem a11183 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0279.g11183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11184 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0279.g11184 ⟨a11183, a11182, trivial, trivial, trivial, trivial, trivial, a11177, trivial⟩

theorem a11185 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0279.g11185 ⟨a11184, a11175, a11160, a11158, trivial⟩

theorem a11186 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0279.g11186 ⟨trivial, trivial, trivial⟩

theorem a11187 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11187 ⟨trivial, trivial, trivial, trivial⟩

theorem a11188 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11188 ⟨trivial, a11187, trivial⟩

theorem a11189 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11189 ⟨trivial, a11188, trivial⟩

theorem a11190 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0279.g11190 ⟨trivial, a11189, trivial, a11186, trivial⟩

theorem a11191 : GoodAt (mkPar 10 4) tab10 [3, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0279.g11191 ⟨trivial, trivial, a11190, trivial⟩

theorem a11192 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11192 ⟨trivial, trivial, trivial, trivial⟩

theorem a11193 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11193 ⟨trivial, trivial, trivial, trivial⟩

theorem a11194 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11194 ⟨trivial, a11193, trivial⟩

theorem a11195 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0279.g11195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11196 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0279.g11196 ⟨a11195, a11194, a11192, trivial⟩

theorem a11197 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0279.g11197 ⟨trivial, trivial, trivial, trivial⟩

theorem a11198 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0279.g11198 ⟨trivial, a11197, trivial⟩

theorem a11199 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0279.g11199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
