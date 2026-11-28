module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0776
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0777
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0778
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0779
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0193

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a31040 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0776.g31040 ⟨trivial, trivial, trivial, trivial⟩

theorem a31041 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31041 ⟨trivial, a31040, trivial⟩

theorem a31042 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0776.g31042 ⟨a31041, a31039, trivial⟩

theorem a31043 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0776.g31043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31044 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31044 ⟨trivial, a31043, trivial⟩

theorem a31045 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0776.g31045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31046 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0776.g31046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31045, trivial⟩

theorem a31047 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0776.g31047 ⟨a31046, a31044, trivial, trivial, trivial, trivial⟩

theorem a31048 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0776.g31048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31049 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0776.g31049 ⟨a31048, trivial, a31047, trivial⟩

theorem a31050 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0776.g31050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31051 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0776.g31051 ⟨a31050, trivial, trivial, trivial, trivial, trivial⟩

theorem a31052 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0776.g31052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31053 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31053 ⟨trivial, a31052, trivial⟩

theorem a31054 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31054 ⟨trivial, a31053, trivial⟩

theorem a31055 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31055 ⟨trivial, a31054, trivial⟩

theorem a31056 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0776.g31056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31057 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31057 ⟨trivial, a31056, trivial⟩

theorem a31058 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31058 ⟨trivial, a31057, trivial⟩

theorem a31059 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0776.g31059 ⟨trivial, trivial, trivial, trivial, trivial, a31058, trivial⟩

theorem a31060 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0776.g31060 ⟨a31059, a31055, a31051, trivial⟩

theorem a31061 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0776.g31061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31062 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0776.g31062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31063 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31063 ⟨trivial, a31062, trivial⟩

theorem a31064 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0776.g31064 ⟨trivial, a31063, trivial, trivial, trivial, trivial, a31061, trivial⟩

theorem a31065 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0776.g31065 ⟨trivial, trivial, a31064, trivial⟩

theorem a31066 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0776.g31066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31067 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0776.g31067 ⟨trivial, trivial, trivial, a31066, trivial⟩

theorem a31068 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31068 ⟨trivial, a31067, trivial⟩

theorem a31069 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0776.g31069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31070 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0776.g31070 ⟨a31069, a31068, trivial, trivial, trivial, trivial, a31065, trivial⟩

theorem a31071 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0776.g31071 ⟨a31070, a31060, a31049, trivial⟩

theorem a31072 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0776.g31072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31073 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0776.g31073 ⟨trivial, trivial, trivial, a31072, trivial⟩

theorem a31074 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0776.g31074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31075 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0776.g31075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31076 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0776.g31076 ⟨trivial, a31075, trivial⟩

theorem a31077 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0776.g31077 ⟨trivial, a31076, trivial, a31074, trivial⟩

theorem a31078 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0776.g31078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31079 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0776.g31079 ⟨a31078, trivial, trivial, trivial, trivial, trivial⟩

theorem a31080 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0777.g31080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31081 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0777.g31081 ⟨a31080, trivial, a31079, trivial⟩

theorem a31082 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0777.g31082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31083 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0777.g31083 ⟨a31082, trivial, trivial, trivial⟩

theorem a31084 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0777.g31084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31085 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0777.g31085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31086 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0777.g31086 ⟨a31085, trivial, a31084, trivial⟩

theorem a31087 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31087 ⟨trivial, a31086, trivial⟩

theorem a31088 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0777.g31088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31089 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0777.g31089 ⟨trivial, trivial, a31088, trivial⟩

theorem a31090 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0777.g31090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31091 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31091 ⟨trivial, a31090, trivial⟩

theorem a31092 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0777.g31092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31093 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0777.g31093 ⟨a31092, a31091, trivial, trivial, trivial, trivial, a31089, trivial⟩

theorem a31094 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0777.g31094 ⟨a31093, a31087, a31083, a31081, trivial⟩

theorem a31095 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31095 ⟨trivial, a31094, trivial⟩

theorem a31096 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0777.g31096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31097 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0777.g31097 ⟨trivial, trivial, a31096, trivial⟩

theorem a31098 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0777.g31098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31099 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0777.g31099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31100 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0777.g31100 ⟨trivial, trivial, a31099, trivial⟩

theorem a31101 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31101 ⟨trivial, a31100, trivial⟩

theorem a31102 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0777.g31102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31103 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0777.g31103 ⟨a31102, a31101, a31098, a31097, trivial⟩

theorem a31104 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0777.g31104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31105 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0777.g31105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31106 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31106 ⟨trivial, a31105, trivial⟩

theorem a31107 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0777.g31107 ⟨trivial, a31106, trivial, trivial, trivial, trivial⟩

theorem a31108 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31108 ⟨trivial, a31107, trivial⟩

theorem a31109 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0777.g31109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31110 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0777.g31110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31109, trivial⟩

theorem a31111 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0777.g31111 ⟨a31110, a31108, trivial, a31104, trivial, trivial, trivial, a31103, trivial⟩

theorem a31112 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0777.g31112 ⟨a31111, a31095, trivial, a31077, a31073, trivial, a31071, trivial⟩

theorem a31113 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0777.g31113 ⟨a31112, a31042, a31006, trivial, trivial⟩

theorem a31114 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0777.g31114 ⟨trivial, trivial, trivial, trivial⟩

theorem a31115 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31115 ⟨trivial, a31114, trivial⟩

theorem a31116 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0777.g31116 ⟨trivial, trivial, trivial, trivial⟩

theorem a31117 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0777.g31117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31116, trivial⟩

theorem a31118 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0777.g31118 ⟨a31117, a31115, trivial, trivial, trivial⟩

theorem a31119 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0777.g31119 ⟨trivial, a31118, trivial⟩

theorem a31120 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0778.g31120 ⟨a31119, a31113, trivial⟩

theorem a31121 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0778.g31121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31122 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31122 ⟨trivial, a31121, trivial⟩

theorem a31123 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0778.g31123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31124 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0778.g31124 ⟨a31123, a31122, trivial, trivial, trivial, trivial⟩

theorem a31125 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0778.g31125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31126 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0778.g31126 ⟨a31125, trivial, a31124, trivial⟩

theorem a31127 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0778.g31127 ⟨trivial, trivial, trivial⟩

theorem a31128 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0778.g31128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31129 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0778.g31129 ⟨a31128, a31127, a31126, trivial⟩

theorem a31130 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31130 ⟨trivial, a31129, trivial⟩

theorem a31131 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0778.g31131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31132 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0778.g31132 ⟨trivial, trivial, a31131, trivial⟩

theorem a31133 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0778.g31133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31134 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0778.g31134 ⟨trivial, a31133, a31132, trivial⟩

theorem a31135 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0778.g31135 ⟨trivial, trivial, trivial, trivial⟩

theorem a31136 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0778.g31136 ⟨trivial, trivial, trivial, a31135, trivial⟩

theorem a31137 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31137 ⟨trivial, a31136, trivial⟩

theorem a31138 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0778.g31138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31139 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0778.g31139 ⟨a31138, a31137, trivial, trivial, trivial, trivial, trivial, a31134, trivial⟩

theorem a31140 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0778.g31140 ⟨a31139, a31130, trivial, trivial, trivial⟩

theorem a31141 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0778.g31141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31142 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0778.g31142 ⟨trivial, trivial, a31141, trivial⟩

theorem a31143 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0778.g31143 ⟨trivial, trivial, trivial⟩

theorem a31144 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0778.g31144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31145 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0778.g31145 ⟨a31144, a31143, trivial, trivial, trivial⟩

theorem a31146 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31146 ⟨trivial, a31145, trivial⟩

theorem a31147 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0778.g31147 ⟨trivial, a31146, a31142, trivial⟩

theorem a31148 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0778.g31148 ⟨trivial, trivial, trivial⟩

theorem a31149 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31149 ⟨trivial, a31148, trivial⟩

theorem a31150 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0778.g31150 ⟨trivial, a31149, trivial⟩

theorem a31151 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0778.g31151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31152 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0778.g31152 ⟨a31151, a31150, trivial, trivial, trivial⟩

theorem a31153 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0778.g31153 ⟨trivial, trivial, trivial, trivial⟩

theorem a31154 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0778.g31154 ⟨a31153, trivial, a31152, trivial⟩

theorem a31155 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0778.g31155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31156 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0778.g31156 ⟨trivial, trivial, trivial, trivial⟩

theorem a31157 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0778.g31157 ⟨trivial, trivial, a31156, trivial⟩

theorem a31158 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0778.g31158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31159 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0778.g31159 ⟨a31158, trivial, trivial, trivial, trivial, trivial⟩

theorem a31160 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0779.g31160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31161 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0779.g31161 ⟨a31160, trivial, trivial, a31159, trivial⟩

theorem a31162 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0779.g31162 ⟨trivial, trivial, trivial, trivial⟩

theorem a31163 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0779.g31163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31164 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0779.g31164 ⟨trivial, trivial, trivial, a31163, trivial⟩

theorem a31165 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0779.g31165 ⟨trivial, trivial, trivial⟩

theorem a31166 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0779.g31166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31167 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0779.g31167 ⟨a31166, a31165, trivial, trivial, trivial, trivial, a31164, trivial⟩

theorem a31168 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0779.g31168 ⟨a31167, a31162, a31161, trivial⟩

theorem a31169 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31169 ⟨trivial, a31168, trivial⟩

theorem a31170 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0779.g31170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31171 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0779.g31171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31172 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0779.g31172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31173 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0779.g31173 ⟨a31172, a31171, a31170, trivial⟩

theorem a31174 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0779.g31174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31175 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31175 ⟨trivial, a31174, trivial⟩

theorem a31176 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0779.g31176 ⟨trivial, a31175, trivial, trivial, trivial⟩

theorem a31177 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31177 ⟨trivial, a31176, trivial⟩

theorem a31178 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0779.g31178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31179 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0779.g31179 ⟨a31178, a31177, trivial, trivial, trivial, trivial, trivial, a31173, trivial⟩

theorem a31180 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0779.g31180 ⟨a31179, a31169, a31157, a31155, trivial, trivial⟩

theorem a31181 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0779.g31181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31182 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31182 ⟨trivial, a31181, trivial⟩

theorem a31183 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0779.g31183 ⟨a31182, a31180, trivial⟩

theorem a31184 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0779.g31184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31185 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0779.g31185 ⟨trivial, trivial, trivial, a31184, trivial⟩

theorem a31186 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0779.g31186 ⟨trivial, trivial, a31185, trivial⟩

theorem a31187 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31187 ⟨trivial, a31186, trivial⟩

theorem a31188 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0779.g31188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31189 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0779.g31189 ⟨a31188, a31187, trivial, trivial, trivial, trivial⟩

theorem a31190 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0779.g31190 ⟨trivial, trivial, trivial, trivial⟩

theorem a31191 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0779.g31191 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31192 : GoodAt (mkPar 11 4) tab11 [3, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0779.g31192 ⟨trivial, trivial, a31191, trivial⟩

theorem a31193 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0779.g31193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31194 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0779.g31194 ⟨trivial, trivial, trivial, a31193, trivial⟩

theorem a31195 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31195 ⟨trivial, a31194, trivial⟩

theorem a31196 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0779.g31196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31197 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0779.g31197 ⟨a31196, a31195, trivial, trivial, trivial, trivial, trivial⟩

theorem a31198 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0779.g31198 ⟨trivial, a31197, trivial⟩

theorem a31199 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0779.g31199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
