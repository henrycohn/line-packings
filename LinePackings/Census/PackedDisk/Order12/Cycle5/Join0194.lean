module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0776
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0777
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0778
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0779
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0193

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a31040 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31040 ⟨trivial, a31039, trivial⟩

theorem a31041 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0776.g31041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31042 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0776.g31042 ⟨a31041, a31040, trivial, trivial, trivial, trivial⟩

theorem a31043 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0776.g31043 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31044 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31044 ⟨trivial, a31043, trivial⟩

theorem a31045 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0776.g31045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31046 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0776.g31046 ⟨trivial, trivial, trivial, trivial, trivial, a31045, trivial⟩

theorem a31047 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0776.g31047 ⟨a31046, a31044, trivial, trivial, trivial, a31042, trivial⟩

theorem a31048 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0776.g31048 ⟨a31047, trivial, a31038, trivial⟩

theorem a31049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0776.g31049 ⟨trivial, trivial, trivial, trivial⟩

theorem a31050 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31050 ⟨trivial, a31049, trivial⟩

theorem a31051 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0776.g31051 ⟨a31050, a31048, trivial⟩

theorem a31052 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0776.g31052 ⟨trivial, trivial, trivial, trivial⟩

theorem a31053 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0776.g31053 ⟨trivial, trivial, trivial⟩

theorem a31054 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0776.g31054 ⟨trivial, a31053, a31052, trivial⟩

theorem a31055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0776.g31055 ⟨a31054, a31051, trivial⟩

theorem a31056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0776.g31056 ⟨trivial, trivial, trivial⟩

theorem a31057 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0776.g31057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31058 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31058 ⟨trivial, a31057, trivial⟩

theorem a31059 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0776.g31059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31058, trivial⟩

theorem a31060 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0776.g31060 ⟨a31059, trivial, a31056, trivial, trivial⟩

theorem a31061 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0776.g31061 ⟨trivial, trivial, trivial⟩

theorem a31062 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31062 ⟨trivial, a31061, trivial⟩

theorem a31063 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0776.g31063 ⟨trivial, a31062, trivial, trivial, trivial, trivial⟩

theorem a31064 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0776.g31064 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31065 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31065 ⟨trivial, a31064, trivial⟩

theorem a31066 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0776.g31066 ⟨trivial, a31065, trivial, trivial, trivial, trivial, trivial, a31063, trivial⟩

theorem a31067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0776.g31067 ⟨a31066, trivial, trivial, a31060, trivial⟩

theorem a31068 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0776.g31068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0776.g31069 ⟨a31068, trivial, trivial, trivial, trivial, trivial⟩

theorem a31070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0776.g31070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31071 ⟨trivial, a31070, trivial⟩

theorem a31072 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0776.g31072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31073 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0776.g31073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31072, trivial⟩

theorem a31074 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0776.g31074 ⟨a31073, a31071, trivial, a31069, trivial⟩

theorem a31075 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31075 ⟨trivial, a31074, trivial⟩

theorem a31076 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0776.g31076 ⟨trivial, trivial, trivial, trivial⟩

theorem a31077 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0776.g31077 ⟨a31076, a31075, trivial⟩

theorem a31078 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0776.g31078 ⟨trivial, trivial, trivial⟩

theorem a31079 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0776.g31079 ⟨trivial, a31078, trivial⟩

theorem a31080 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0777.g31080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31081 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0777.g31081 ⟨a31080, a31079, trivial, trivial, trivial, trivial⟩

theorem a31082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0777.g31082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31083 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0777.g31083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31082, trivial⟩

theorem a31084 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0777.g31084 ⟨a31083, trivial, a31081, trivial⟩

theorem a31085 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31085 ⟨trivial, a31084, trivial⟩

theorem a31086 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0777.g31086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31087 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0777.g31087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31088 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31088 ⟨trivial, a31087, trivial⟩

theorem a31089 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0777.g31089 ⟨trivial, a31088, trivial, trivial, a31086, trivial⟩

theorem a31090 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0777.g31090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31091 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31091 ⟨trivial, a31090, trivial⟩

theorem a31092 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31092 ⟨trivial, a31091, trivial⟩

theorem a31093 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0777.g31093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31094 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0777.g31094 ⟨trivial, trivial, trivial, a31093, trivial⟩

theorem a31095 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31095 ⟨trivial, a31094, trivial⟩

theorem a31096 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0777.g31096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31097 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0777.g31097 ⟨a31096, a31095, a31092, trivial, trivial, trivial, trivial, a31089, trivial⟩

theorem a31098 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0777.g31098 ⟨a31097, a31085, a31077, trivial, trivial, trivial, a31067, trivial⟩

theorem a31099 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0777.g31099 ⟨a31098, a31055, trivial, trivial⟩

theorem a31100 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0777.g31100 ⟨trivial, trivial, trivial⟩

theorem a31101 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0777.g31101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0777.g31102 ⟨a31101, a31100, trivial, trivial⟩

theorem a31103 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31103 ⟨trivial, a31102, trivial⟩

theorem a31104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0777.g31104 ⟨a31103, a31099, trivial⟩

theorem a31105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0777.g31105 ⟨trivial, trivial, trivial⟩

theorem a31106 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0777.g31106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31107 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0777.g31107 ⟨a31106, a31105, trivial, trivial⟩

theorem a31108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0777.g31108 ⟨trivial, trivial, trivial, trivial⟩

theorem a31109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31109 ⟨trivial, a31108, trivial⟩

theorem a31110 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31110 ⟨trivial, a31109, trivial⟩

theorem a31111 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0777.g31111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31112 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0777.g31112 ⟨a31111, a31110, trivial, trivial⟩

theorem a31113 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0777.g31113 ⟨trivial, a31112, trivial⟩

theorem a31114 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0777.g31114 ⟨trivial, a31113, a31107, trivial⟩

theorem a31115 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0777.g31115 ⟨a31114, a31104, trivial⟩

theorem a31116 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0777.g31116 ⟨trivial, trivial, trivial, trivial⟩

theorem a31117 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0777.g31117 ⟨trivial, trivial, trivial⟩

theorem a31118 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0777.g31118 ⟨trivial, a31117, trivial, a31116, trivial⟩

theorem a31119 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0777.g31119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31120 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0778.g31120 ⟨a31119, a31118, trivial⟩

theorem a31121 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0778.g31121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31122 ⟨trivial, a31121, trivial⟩

theorem a31123 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0778.g31123 ⟨trivial, trivial, a31122, trivial, trivial⟩

theorem a31124 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0778.g31124 ⟨trivial, trivial, trivial, a31123, trivial⟩

theorem a31125 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0778.g31125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31126 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31126 ⟨trivial, a31125, trivial⟩

theorem a31127 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0778.g31127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31128 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0778.g31128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31129 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0778.g31129 ⟨trivial, trivial, trivial, a31128, trivial⟩

theorem a31130 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31130 ⟨trivial, a31129, trivial⟩

theorem a31131 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0778.g31131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31132 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0778.g31132 ⟨a31131, a31130, a31127, a31126, trivial, trivial, trivial, a31124, trivial⟩

theorem a31133 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0778.g31133 ⟨a31132, trivial, a31120, trivial, trivial⟩

theorem a31134 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0778.g31134 ⟨trivial, trivial, trivial⟩

theorem a31135 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0778.g31135 ⟨trivial, trivial, trivial, trivial⟩

theorem a31136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0778.g31136 ⟨trivial, trivial, a31135, trivial⟩

theorem a31137 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0778.g31137 ⟨trivial, trivial, trivial, trivial⟩

theorem a31138 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31138 ⟨trivial, a31137, trivial⟩

theorem a31139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0778.g31139 ⟨trivial, a31138, a31136, trivial⟩

theorem a31140 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0778.g31140 ⟨trivial, trivial, trivial⟩

theorem a31141 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0778.g31141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31140, trivial⟩

theorem a31142 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0778.g31142 ⟨a31141, trivial, trivial, trivial, trivial⟩

theorem a31143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0778.g31143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31144 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0778.g31144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31143, trivial⟩

theorem a31145 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0778.g31145 ⟨a31144, trivial, a31142, trivial⟩

theorem a31146 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31146 ⟨trivial, a31145, trivial⟩

theorem a31147 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0778.g31147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31148 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0778.g31148 ⟨trivial, trivial, trivial, a31147, trivial⟩

theorem a31149 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0778.g31149 ⟨trivial, trivial, trivial, trivial⟩

theorem a31150 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0778.g31150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31151 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0778.g31151 ⟨trivial, trivial, trivial, a31150, trivial⟩

theorem a31152 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31152 ⟨trivial, a31151, trivial⟩

theorem a31153 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0778.g31153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31154 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0778.g31154 ⟨a31153, a31152, trivial, a31149, trivial, trivial, trivial, a31148, trivial⟩

theorem a31155 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0778.g31155 ⟨a31154, a31146, a31139, trivial, trivial⟩

theorem a31156 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0778.g31156 ⟨trivial, a31155, trivial⟩

theorem a31157 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0778.g31157 ⟨trivial, trivial, trivial, trivial⟩

theorem a31158 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0778.g31158 ⟨a31157, a31156, trivial⟩

theorem a31159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0778.g31159 ⟨trivial, trivial, trivial, trivial⟩

theorem a31160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0779.g31160 ⟨trivial, trivial, trivial, trivial⟩

theorem a31161 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31161 ⟨trivial, a31160, trivial⟩

theorem a31162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0779.g31162 ⟨trivial, a31161, trivial, a31159, trivial⟩

theorem a31163 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0779.g31163 ⟨trivial, trivial, trivial, trivial⟩

theorem a31164 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31164 ⟨trivial, a31163, trivial⟩

theorem a31165 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0779.g31165 ⟨trivial, a31164, a31162, trivial⟩

theorem a31166 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0779.g31166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31167 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0779.g31167 ⟨trivial, trivial, trivial, a31166, trivial⟩

theorem a31168 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0779.g31168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31169 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0779.g31169 ⟨trivial, trivial, a31168, trivial⟩

theorem a31170 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0779.g31170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31171 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0779.g31171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31172 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0779.g31172 ⟨trivial, trivial, a31171, trivial⟩

theorem a31173 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31173 ⟨trivial, a31172, trivial⟩

theorem a31174 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0779.g31174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31175 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0779.g31175 ⟨a31174, a31173, a31170, a31169, trivial, trivial, trivial, a31167, trivial⟩

theorem a31176 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0779.g31176 ⟨a31175, a31165, trivial, trivial⟩

theorem a31177 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31177 ⟨trivial, a31176, trivial⟩

theorem a31178 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0779.g31178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31179 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0779.g31179 ⟨trivial, trivial, trivial, a31178, trivial⟩

theorem a31180 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31180 ⟨trivial, a31179, trivial⟩

theorem a31181 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0779.g31181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31182 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0779.g31182 ⟨a31181, a31180, trivial, trivial, trivial, trivial⟩

theorem a31183 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0779.g31183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31184 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31184 ⟨trivial, a31183, trivial⟩

theorem a31185 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0779.g31185 ⟨trivial, a31184, trivial, trivial, trivial, trivial⟩

theorem a31186 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31186 ⟨trivial, a31185, trivial⟩

theorem a31187 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31187 ⟨trivial, a31186, trivial⟩

theorem a31188 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0779.g31188 ⟨trivial, trivial, trivial, trivial⟩

theorem a31189 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31189 ⟨trivial, a31188, trivial⟩

theorem a31190 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0779.g31190 ⟨trivial, a31189, trivial, trivial, trivial⟩

theorem a31191 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31191 ⟨trivial, a31190, trivial⟩

theorem a31192 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0779.g31192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31193 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 62 Block0779.g31193 ⟨a31192, a31191, a31187, trivial, trivial, trivial, trivial, trivial, a31182, trivial⟩

theorem a31194 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0779.g31194 ⟨a31193, a31177, a31158, a31134, trivial, trivial, a31133, trivial⟩

theorem a31195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0779.g31195 ⟨a31194, a31115, trivial, trivial⟩

theorem a31196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0779.g31196 ⟨trivial, trivial, trivial, trivial⟩

theorem a31197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31197 ⟨trivial, a31196, trivial⟩

theorem a31198 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0779.g31198 ⟨trivial, a31197, trivial⟩

theorem a31199 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0779.g31199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
