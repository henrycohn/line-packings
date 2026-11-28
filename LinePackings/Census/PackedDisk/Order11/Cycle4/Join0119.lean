module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0476
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0477
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0478
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0479
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0118

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a19040 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0476.g19040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19041 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19041 ⟨trivial, a19040, trivial⟩

theorem a19042 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0476.g19042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19043 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0476.g19043 ⟨trivial, trivial, a19042, trivial⟩

theorem a19044 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19044 ⟨trivial, a19043, trivial⟩

theorem a19045 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0476.g19045 ⟨trivial, a19044, trivial, trivial, trivial, trivial, trivial, a19041, trivial⟩

theorem a19046 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0476.g19046 ⟨a19045, a19039, trivial, a19035, trivial, trivial⟩

theorem a19047 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19047 ⟨trivial, a19046, trivial⟩

theorem a19048 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0476.g19048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19049 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0476.g19049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19050 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19050 ⟨trivial, a19049, trivial⟩

theorem a19051 : GoodAt (mkPar 11 4) tab11 [5, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19051 ⟨trivial, a19050, trivial⟩

theorem a19052 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0476.g19052 ⟨trivial, trivial, trivial⟩

theorem a19053 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19053 ⟨trivial, a19052, trivial⟩

theorem a19054 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0476.g19054 ⟨trivial, a19053, trivial, trivial, trivial, trivial, trivial⟩

theorem a19055 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19055 ⟨trivial, a19054, trivial⟩

theorem a19056 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0476.g19056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19057 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 30 Block0476.g19057 ⟨a19056, a19055, a19051, trivial, trivial, trivial, trivial, a19048, trivial⟩

theorem a19058 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0476.g19058 ⟨a19057, a19047, a19034, trivial, trivial, trivial, a19025, trivial⟩

theorem a19059 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0476.g19059 ⟨a19058, trivial, trivial⟩

theorem a19060 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0476.g19060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19061 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0476.g19061 ⟨a19060, trivial, trivial⟩

theorem a19062 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19062 ⟨trivial, a19061, trivial⟩

theorem a19063 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0476.g19063 ⟨a19062, a19059, trivial⟩

theorem a19064 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0476.g19064 ⟨trivial, trivial, trivial, trivial⟩

theorem a19065 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19065 ⟨trivial, a19064, trivial⟩

theorem a19066 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0476.g19066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19067 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0476.g19067 ⟨trivial, trivial, trivial, trivial⟩

theorem a19068 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0476.g19068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19069 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0476.g19069 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19070 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0476.g19070 ⟨trivial, a19069, trivial⟩

theorem a19071 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0476.g19071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19072 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0476.g19072 ⟨a19071, a19070, a19068, a19067, trivial, trivial, trivial, a19066, trivial⟩

theorem a19073 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0476.g19073 ⟨a19072, a19065, trivial, trivial⟩

theorem a19074 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0476.g19074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19075 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0476.g19075 ⟨a19074, trivial, trivial, trivial⟩

theorem a19076 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0476.g19076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19077 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0476.g19077 ⟨trivial, trivial, trivial, trivial⟩

theorem a19078 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0476.g19078 ⟨trivial, trivial, trivial, trivial, a19077, trivial⟩

theorem a19079 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0476.g19079 ⟨trivial, trivial, a19078, trivial⟩

theorem a19080 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0477.g19080 ⟨trivial, trivial, trivial, trivial⟩

theorem a19081 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19081 ⟨trivial, a19080, trivial⟩

theorem a19082 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0477.g19082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19083 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0477.g19083 ⟨a19082, a19081, trivial, trivial, trivial, trivial, trivial, a19079, trivial⟩

theorem a19084 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0477.g19084 ⟨a19083, a19076, a19075, trivial, trivial⟩

theorem a19085 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19085 ⟨trivial, a19084, trivial⟩

theorem a19086 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0477.g19086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19087 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0477.g19087 ⟨trivial, trivial, trivial, trivial⟩

theorem a19088 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0477.g19088 ⟨trivial, trivial, trivial⟩

theorem a19089 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0477.g19089 ⟨trivial, a19088, trivial, trivial, trivial, trivial⟩

theorem a19090 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19090 ⟨trivial, a19089, trivial⟩

theorem a19091 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0477.g19091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19092 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0477.g19092 ⟨a19091, a19090, trivial, a19087, trivial, trivial, trivial, a19086, trivial⟩

theorem a19093 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0477.g19093 ⟨a19092, a19085, trivial, trivial, trivial⟩

theorem a19094 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19094 ⟨trivial, a19093, trivial⟩

theorem a19095 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0477.g19095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19096 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19096 ⟨trivial, a19095, trivial⟩

theorem a19097 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0477.g19097 ⟨trivial, a19096, trivial, trivial, trivial⟩

theorem a19098 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0477.g19098 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19099 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19099 ⟨trivial, a19098, trivial⟩

theorem a19100 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0477.g19100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19101 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0477.g19101 ⟨a19100, a19099, trivial, trivial, trivial, trivial⟩

theorem a19102 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19102 ⟨trivial, a19101, trivial⟩

theorem a19103 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0477.g19103 ⟨trivial, a19102, trivial, trivial, trivial, trivial, trivial, a19097, trivial⟩

theorem a19104 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0477.g19104 ⟨a19103, a19094, trivial, trivial, a19073, trivial⟩

theorem a19105 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0477.g19105 ⟨a19104, a19063, a19016, trivial⟩

theorem a19106 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0477.g19106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19107 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0477.g19107 ⟨a19106, trivial, trivial, trivial⟩

theorem a19108 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0477.g19108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19109 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0477.g19109 ⟨a19108, trivial, trivial⟩

theorem a19110 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19110 ⟨trivial, a19109, trivial⟩

theorem a19111 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0477.g19111 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19112 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0477.g19112 ⟨a19111, a19110, a19107, trivial⟩

theorem a19113 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0477.g19113 ⟨a19112, trivial⟩

theorem a19114 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0477.g19114 ⟨a19113, a19105, trivial⟩

theorem a19115 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0477.g19115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19116 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0477.g19116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19117 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19117 ⟨trivial, a19116, trivial⟩

theorem a19118 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 21 Block0477.g19118 ⟨trivial, a19117, trivial, a19115, trivial, trivial⟩

theorem a19119 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0477.g19119 ⟨trivial, a19118, trivial⟩

theorem a19120 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0478.g19120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19121 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0478.g19121 ⟨a19120, a19119, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19122 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0478.g19122 ⟨a19121, trivial, trivial, trivial⟩

theorem a19123 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0478.g19123 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19124 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19124 ⟨trivial, a19123, trivial⟩

theorem a19125 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19125 ⟨trivial, a19124, trivial⟩

theorem a19126 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0478.g19126 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19127 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19127 ⟨trivial, a19126, trivial⟩

theorem a19128 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 79 Block0478.g19128 ⟨trivial, a19127, a19125, trivial, trivial, trivial, trivial, trivial⟩

theorem a19129 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0478.g19129 ⟨a19128, trivial, trivial⟩

theorem a19130 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19130 ⟨trivial, a19129, trivial⟩

theorem a19131 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0478.g19131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19132 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19132 ⟨trivial, a19131, trivial⟩

theorem a19133 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0478.g19133 ⟨trivial, a19132, trivial, trivial, trivial⟩

theorem a19134 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19134 ⟨trivial, a19133, trivial⟩

theorem a19135 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0478.g19135 ⟨trivial, a19134, trivial, trivial, trivial, trivial⟩

theorem a19136 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0478.g19136 ⟨a19135, a19130, a19122, trivial⟩

theorem a19137 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0478.g19137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19138 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0478.g19138 ⟨a19137, trivial, trivial, trivial, trivial⟩

theorem a19139 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0478.g19139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19140 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19140 ⟨trivial, a19139, trivial⟩

theorem a19141 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19141 ⟨trivial, a19140, trivial⟩

theorem a19142 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0478.g19142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19143 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0478.g19143 ⟨a19142, a19141, trivial, trivial, trivial⟩

theorem a19144 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19144 ⟨trivial, a19143, trivial⟩

theorem a19145 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0478.g19145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19146 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19146 ⟨trivial, a19145, trivial⟩

theorem a19147 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0478.g19147 ⟨trivial, a19146, trivial, trivial, trivial, trivial, trivial⟩

theorem a19148 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0478.g19148 ⟨a19147, a19144, trivial, a19138, trivial⟩

theorem a19149 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0478.g19149 ⟨a19148, trivial⟩

theorem a19150 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0478.g19150 ⟨trivial, trivial, trivial, trivial⟩

theorem a19151 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0478.g19151 ⟨trivial, trivial, a19150, trivial⟩

theorem a19152 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0478.g19152 ⟨trivial, trivial, trivial⟩

theorem a19153 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0478.g19153 ⟨trivial, trivial, trivial, trivial⟩

theorem a19154 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0478.g19154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19155 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0478.g19155 ⟨trivial, a19154, trivial⟩

theorem a19156 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0478.g19156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19157 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 23 Block0478.g19157 ⟨a19156, a19155, trivial, a19153, trivial, trivial, trivial, trivial⟩

theorem a19158 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0478.g19158 ⟨a19157, a19152, a19151, trivial, trivial⟩

theorem a19159 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0478.g19159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19160 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0479.g19160 ⟨a19159, trivial, trivial⟩

theorem a19161 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0479.g19161 ⟨trivial, trivial, a19160, trivial⟩

theorem a19162 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0479.g19162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19163 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0479.g19163 ⟨a19162, trivial, trivial, trivial, trivial⟩

theorem a19164 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0479.g19164 ⟨trivial, trivial, trivial, trivial⟩

theorem a19165 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0479.g19165 ⟨trivial, trivial, trivial, trivial⟩

theorem a19166 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19166 ⟨trivial, a19165, trivial⟩

theorem a19167 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0479.g19167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19168 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0479.g19168 ⟨trivial, trivial, trivial, a19167, trivial⟩

theorem a19169 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0479.g19169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19168, trivial⟩

theorem a19170 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0479.g19170 ⟨a19169, a19166, a19164, trivial, trivial, trivial⟩

theorem a19171 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19171 ⟨trivial, a19170, trivial⟩

theorem a19172 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0479.g19172 ⟨trivial, trivial, trivial, trivial⟩

theorem a19173 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0479.g19173 ⟨a19172, a19171, a19163, trivial⟩

theorem a19174 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0479.g19174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19175 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0479.g19175 ⟨a19174, trivial, trivial, trivial, trivial, trivial⟩

theorem a19176 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0479.g19176 ⟨trivial, trivial, trivial, trivial⟩

theorem a19177 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0479.g19177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19178 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19178 ⟨trivial, a19177, trivial⟩

theorem a19179 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0479.g19179 ⟨trivial, a19178, trivial, trivial⟩

theorem a19180 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0479.g19180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19181 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19181 ⟨trivial, a19180, trivial⟩

theorem a19182 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0479.g19182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19183 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0479.g19183 ⟨a19182, a19181, a19179, a19176, trivial, trivial, trivial, a19175, trivial⟩

theorem a19184 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0479.g19184 ⟨a19183, a19173, trivial, trivial, trivial⟩

theorem a19185 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0479.g19185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19186 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19186 ⟨trivial, a19185, trivial⟩

theorem a19187 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0479.g19187 ⟨a19186, a19184, trivial⟩

theorem a19188 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0479.g19188 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19189 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0479.g19189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19190 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0479.g19190 ⟨a19189, a19188, trivial, trivial, trivial⟩

theorem a19191 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0479.g19191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19192 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0479.g19192 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19193 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19193 ⟨trivial, a19192, trivial⟩

theorem a19194 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0479.g19194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19195 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0479.g19195 ⟨a19194, a19193, a19191, trivial, trivial, trivial⟩

theorem a19196 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0479.g19196 ⟨trivial, a19195, trivial⟩

theorem a19197 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0479.g19197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19198 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0479.g19198 ⟨a19197, a19196, trivial, trivial, trivial, a19190, trivial⟩

theorem a19199 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0479.g19199 ⟨a19198, a19187, a19161, a19158, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
