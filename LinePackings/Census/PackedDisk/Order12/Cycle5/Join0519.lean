module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2076
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2077
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2078
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2079
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0517
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0518

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83040 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2076.g83040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2076.g83041 ⟨a83040, a83039, trivial, trivial⟩

theorem a83042 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83042 ⟨trivial, a83041, trivial⟩

theorem a83043 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2076.g83043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83044 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2076.g83044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83045 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83045 ⟨trivial, a83044, trivial⟩

theorem a83046 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2076.g83046 ⟨trivial, a83045, trivial, trivial, trivial, a83043, trivial⟩

theorem a83047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2076.g83047 ⟨a83046, a83042, a83036, trivial⟩

theorem a83048 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83048 ⟨trivial, a83047, trivial⟩

theorem a83049 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2076.g83049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83050 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2076.g83050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83051 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2076.g83051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83052 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83052 ⟨trivial, a83051, trivial⟩

theorem a83053 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2076.g83053 ⟨trivial, a83052, trivial, a83050, trivial⟩

theorem a83054 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83054 ⟨trivial, a83053, trivial⟩

theorem a83055 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2076.g83055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83056 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2076.g83056 ⟨a83055, a83054, trivial, trivial, trivial, a83049, trivial⟩

theorem a83057 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2076.g83057 ⟨a83056, a83048, a83031, trivial⟩

theorem a83058 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2076.g83058 ⟨a83057, trivial⟩

theorem a83059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2076.g83059 ⟨trivial, trivial, trivial, trivial⟩

theorem a83060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83060 ⟨trivial, a83059, trivial⟩

theorem a83061 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2076.g83061 ⟨trivial, a83060, trivial, trivial⟩

theorem a83062 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2076.g83062 ⟨trivial, trivial, trivial, trivial⟩

theorem a83063 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2076.g83063 ⟨trivial, a83062, trivial, trivial⟩

theorem a83064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2076.g83064 ⟨trivial, trivial, trivial, trivial⟩

theorem a83065 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83065 ⟨trivial, a83064, trivial⟩

theorem a83066 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2076.g83066 ⟨trivial, a83065, a83063, trivial⟩

theorem a83067 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83067 ⟨trivial, a83066, trivial⟩

theorem a83068 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2076.g83068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83069 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2076.g83069 ⟨a83068, a83067, trivial, a83061, trivial⟩

theorem a83070 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2076.g83070 ⟨a83069, trivial⟩

theorem a83071 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2076.g83071 ⟨a83070, a83058, trivial, trivial, a83019, trivial⟩

theorem a83072 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2076.g83072 ⟨a83071, a82994, a82934, trivial, a82818, trivial⟩

theorem a83073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2076.g83073 ⟨a83072, trivial, trivial⟩

theorem a83074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2076.g83074 ⟨a83073, trivial, trivial⟩

theorem a83075 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2076.g83075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2076.g83076 ⟨a83075, trivial, trivial⟩

theorem a83077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2076.g83077 ⟨a83076, trivial, trivial⟩

theorem a83078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2076.g83078 ⟨trivial, a83077, trivial⟩

theorem a83079 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2076.g83079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2077.g83080 ⟨a83079, trivial, a83078, trivial⟩

theorem a83081 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2077.g83081 ⟨trivial, trivial, trivial, trivial⟩

theorem a83082 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83082 ⟨trivial, a83081, trivial⟩

theorem a83083 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83083 ⟨trivial, a83082, trivial⟩

theorem a83084 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2077.g83084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2077.g83085 ⟨a83084, a83083, trivial, trivial, trivial⟩

theorem a83086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2077.g83086 ⟨a83085, trivial, trivial⟩

theorem a83087 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83087 ⟨trivial, a83086, trivial⟩

theorem a83088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2077.g83088 ⟨trivial, trivial, trivial, trivial⟩

theorem a83089 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2077.g83089 ⟨trivial, trivial, trivial, trivial⟩

theorem a83090 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83090 ⟨trivial, a83089, trivial⟩

theorem a83091 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83091 ⟨trivial, a83090, trivial⟩

theorem a83092 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2077.g83092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83093 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2077.g83093 ⟨a83092, a83091, trivial, trivial, a83088, trivial⟩

theorem a83094 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2077.g83094 ⟨a83093, a83087, trivial⟩

theorem a83095 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83095 ⟨trivial, a83094, trivial⟩

theorem a83096 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2077.g83096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83097 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2077.g83097 ⟨trivial, trivial, trivial⟩

theorem a83098 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2077.g83098 ⟨trivial, trivial, a83097, trivial⟩

theorem a83099 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83099 ⟨trivial, a83098, trivial⟩

theorem a83100 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2077.g83100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83101 : GoodAt (mkPar 12 5) tab12 [7, 8, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83101 ⟨trivial, a83100, trivial⟩

theorem a83102 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2077.g83102 ⟨trivial, a83101, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83103 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2077.g83103 ⟨a83102, a83099, trivial, trivial, trivial, trivial, trivial, trivial, a83096, trivial⟩

theorem a83104 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2077.g83104 ⟨a83103, a83095, trivial, trivial, a83080, trivial⟩

theorem a83105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2077.g83105 ⟨a83104, trivial, trivial⟩

theorem a83106 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2077.g83106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83107 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2077.g83107 ⟨a83106, trivial, trivial, trivial⟩

theorem a83108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2077.g83108 ⟨a83107, trivial, trivial⟩

theorem a83109 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83109 ⟨trivial, a83108, trivial⟩

theorem a83110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2077.g83110 ⟨trivial, trivial, trivial, trivial⟩

theorem a83111 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2077.g83111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2077.g83112 ⟨a83111, trivial, trivial, trivial, a83110, trivial⟩

theorem a83113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2077.g83113 ⟨a83112, a83109, trivial⟩

theorem a83114 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83114 ⟨trivial, a83113, trivial⟩

theorem a83115 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2077.g83115 ⟨trivial, trivial, trivial⟩

theorem a83116 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2077.g83116 ⟨trivial, trivial, a83115, trivial⟩

theorem a83117 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2077.g83117 ⟨trivial, a83116, trivial⟩

theorem a83118 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2077.g83118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83119 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2077.g83119 ⟨a83118, a83117, trivial, trivial, trivial, trivial, trivial⟩

theorem a83120 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2078.g83120 ⟨a83119, a83114, trivial, trivial⟩

theorem a83121 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2078.g83121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2078.g83122 ⟨a83121, trivial, trivial, trivial, trivial⟩

theorem a83123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2078.g83123 ⟨a83122, trivial, trivial⟩

theorem a83124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2078.g83124 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2078.g83125 ⟨a83124, a83123, trivial⟩

theorem a83126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83126 ⟨trivial, trivial, trivial, trivial⟩

theorem a83127 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2078.g83127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83128 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2078.g83128 ⟨a83127, trivial, trivial, trivial, a83126, trivial⟩

theorem a83129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2078.g83129 ⟨a83128, a83125, trivial⟩

theorem a83130 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83130 ⟨trivial, a83129, trivial⟩

theorem a83131 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83131 ⟨trivial, trivial, trivial, trivial⟩

theorem a83132 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83132 ⟨trivial, trivial, trivial, trivial⟩

theorem a83133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83133 ⟨trivial, trivial, trivial, trivial⟩

theorem a83134 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83134 ⟨trivial, a83133, trivial⟩

theorem a83135 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2078.g83135 ⟨trivial, a83134, a83132, trivial⟩

theorem a83136 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83136 ⟨trivial, a83135, trivial⟩

theorem a83137 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2078.g83137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83138 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2078.g83138 ⟨a83137, a83136, trivial, trivial, trivial, a83131, trivial⟩

theorem a83139 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2078.g83139 ⟨a83138, a83130, trivial, trivial⟩

theorem a83140 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83140 ⟨trivial, a83139, trivial⟩

theorem a83141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2078.g83141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2078.g83142 ⟨a83141, trivial, trivial⟩

theorem a83143 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83143 ⟨trivial, a83142, trivial⟩

theorem a83144 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2078.g83144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83145 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2078.g83145 ⟨a83144, trivial, a83143, trivial⟩

theorem a83146 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83146 ⟨trivial, a83145, trivial⟩

theorem a83147 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2078.g83147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83148 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2078.g83148 ⟨a83147, a83146, trivial, trivial, trivial⟩

theorem a83149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83149 ⟨trivial, trivial, trivial, trivial⟩

theorem a83150 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2078.g83150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83151 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2078.g83151 ⟨a83150, a83149, trivial, trivial⟩

theorem a83152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83152 ⟨trivial, trivial, trivial, trivial⟩

theorem a83153 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83153 ⟨trivial, trivial, trivial, trivial⟩

theorem a83154 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2078.g83154 ⟨trivial, a83153, trivial⟩

theorem a83155 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2078.g83155 ⟨trivial, a83154, a83152, trivial⟩

theorem a83156 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2078.g83156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83157 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2078.g83157 ⟨trivial, trivial, trivial, trivial⟩

theorem a83158 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2078.g83158 ⟨trivial, trivial, a83157, trivial, trivial, trivial, a83156, trivial⟩

theorem a83159 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2078.g83159 ⟨a83158, trivial, a83155, a83151, trivial⟩

theorem a83160 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83160 ⟨trivial, a83159, trivial⟩

theorem a83161 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2079.g83161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83162 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2079.g83162 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83163 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83163 ⟨trivial, a83162, trivial⟩

theorem a83164 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2079.g83164 ⟨trivial, a83163, trivial, trivial, trivial, trivial, a83161, trivial⟩

theorem a83165 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2079.g83165 ⟨a83164, a83160, trivial, trivial, trivial⟩

theorem a83166 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2079.g83166 ⟨a83165, trivial⟩

theorem a83167 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83167 ⟨trivial, a83166, trivial⟩

theorem a83168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2079.g83168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2079.g83169 ⟨a83168, trivial, trivial⟩

theorem a83170 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83170 ⟨trivial, a83169, trivial⟩

theorem a83171 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2079.g83171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83172 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2079.g83172 ⟨a83171, trivial, a83170, trivial⟩

theorem a83173 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83173 ⟨trivial, a83172, trivial⟩

theorem a83174 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2079.g83174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83175 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2079.g83175 ⟨a83174, a83173, trivial, trivial, trivial⟩

theorem a83176 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83176 ⟨trivial, a83175, trivial⟩

theorem a83177 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2079.g83177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83178 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2079.g83178 ⟨trivial, trivial, trivial, trivial⟩

theorem a83179 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2079.g83179 ⟨trivial, trivial, trivial, trivial⟩

theorem a83180 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2079.g83180 ⟨trivial, trivial, a83179, a83178, trivial⟩

theorem a83181 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83181 ⟨trivial, a83180, trivial⟩

theorem a83182 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2079.g83182 ⟨trivial, a83181, trivial, trivial, trivial, trivial⟩

theorem a83183 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2079.g83183 ⟨a83182, trivial⟩

theorem a83184 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2079.g83184 ⟨trivial, a83183, trivial, trivial, trivial, a83177, trivial⟩

theorem a83185 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2079.g83185 ⟨a83184, a83176, a83167, trivial, trivial, a83148, trivial⟩

theorem a83186 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2079.g83186 ⟨a83185, a83140, trivial, trivial, a83120, trivial⟩

theorem a83187 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2079.g83187 ⟨a83186, trivial, trivial, a83105, trivial⟩

theorem a83188 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2079.g83188 ⟨a83187, a83074, trivial⟩

theorem a83189 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2079.g83189 ⟨trivial, trivial, trivial, trivial⟩

theorem a83190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2079.g83190 ⟨trivial, trivial, trivial, trivial⟩

theorem a83191 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2079.g83191 ⟨trivial, a83190, trivial⟩

theorem a83192 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2079.g83192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83193 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2079.g83193 ⟨a83192, a83191, trivial, a83189, trivial⟩

theorem a83194 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2079.g83194 ⟨a83193, trivial⟩

theorem a83195 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2079.g83195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83196 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2079.g83196 ⟨a83195, trivial⟩

theorem a83197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2079.g83197 ⟨a83196, a83194, trivial, trivial, trivial⟩

theorem a83198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2079.g83198 ⟨a83197, trivial, trivial⟩

theorem a83199 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2079.g83199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
