module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2176
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2177
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2178
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2179
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0543

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87040 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2176.g87040 ⟨trivial, trivial, a87039, trivial⟩

theorem a87041 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2176.g87041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87042 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2176.g87042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2176.g87043 ⟨a87042, a87041, trivial⟩

theorem a87044 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2176.g87044 ⟨a87043, trivial⟩

theorem a87045 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2176.g87045 ⟨trivial, a87044, trivial, trivial⟩

theorem a87046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2176.g87046 ⟨trivial, trivial, trivial⟩

theorem a87047 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2176.g87047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87048 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2176.g87048 ⟨a87047, a87046, trivial⟩

theorem a87049 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87049 ⟨trivial, a87048, trivial⟩

theorem a87050 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2176.g87050 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87051 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2176.g87051 ⟨a87050, a87049, a87045, trivial⟩

theorem a87052 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2176.g87052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87053 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87053 ⟨trivial, a87052, trivial⟩

theorem a87054 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2176.g87054 ⟨trivial, a87053, trivial, trivial, trivial⟩

theorem a87055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2176.g87055 ⟨trivial, trivial, a87054, trivial⟩

theorem a87056 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2176.g87056 ⟨trivial, trivial, a87055, trivial⟩

theorem a87057 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87057 ⟨trivial, a87056, trivial⟩

theorem a87058 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2176.g87058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87059 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2176.g87059 ⟨trivial, trivial, trivial⟩

theorem a87060 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2176.g87060 ⟨a87059, trivial⟩

theorem a87061 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2176.g87061 ⟨trivial, a87060, trivial, trivial⟩

theorem a87062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2176.g87062 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2176.g87063 ⟨trivial, trivial, a87062, trivial⟩

theorem a87064 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2176.g87064 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87065 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2176.g87065 ⟨a87064, trivial, a87063, trivial⟩

theorem a87066 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2176.g87066 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87067 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2176.g87067 ⟨a87066, a87065, trivial⟩

theorem a87068 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87068 ⟨trivial, a87067, trivial⟩

theorem a87069 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2176.g87069 ⟨trivial, trivial, trivial⟩

theorem a87070 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2176.g87070 ⟨a87069, trivial⟩

theorem a87071 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2176.g87071 ⟨a87070, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2176.g87072 ⟨a87071, a87068, a87061, a87058, trivial, trivial, a87057, trivial⟩

theorem a87073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2176.g87073 ⟨a87072, a87051, a87040, trivial, trivial⟩

theorem a87074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2176.g87074 ⟨a87073, trivial, trivial⟩

theorem a87075 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2176.g87075 ⟨trivial, trivial, trivial, trivial⟩

theorem a87076 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2176.g87076 ⟨trivial, trivial, a87075, trivial⟩

theorem a87077 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87077 ⟨trivial, a87076, trivial⟩

theorem a87078 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2176.g87078 ⟨trivial, a87077, trivial⟩

theorem a87079 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2176.g87079 ⟨trivial, a87078, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87080 ⟨a87079, trivial, trivial⟩

theorem a87081 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2177.g87081 ⟨trivial, trivial, trivial⟩

theorem a87082 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87082 ⟨trivial, a87081, trivial⟩

theorem a87083 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2177.g87083 ⟨trivial, a87082, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87084 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87084 ⟨a87083, trivial, trivial⟩

theorem a87085 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87085 ⟨trivial, a87084, trivial⟩

theorem a87086 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2177.g87086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2177.g87087 ⟨trivial, trivial, trivial, trivial⟩

theorem a87088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87088 ⟨trivial, a87087, trivial⟩

theorem a87089 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87089 ⟨trivial, a87088, trivial⟩

theorem a87090 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2177.g87090 ⟨trivial, a87089, trivial, trivial⟩

theorem a87091 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87091 ⟨trivial, a87090, trivial⟩

theorem a87092 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 175 Block2177.g87092 ⟨trivial, a87091, trivial, a87086, trivial, trivial, trivial, trivial, trivial⟩

theorem a87093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2177.g87093 ⟨a87092, a87085, trivial, trivial, a87080, trivial⟩

theorem a87094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2177.g87094 ⟨a87093, a87074, trivial⟩

theorem a87095 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2177.g87095 ⟨trivial, trivial, trivial⟩

theorem a87096 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2177.g87096 ⟨trivial, trivial, trivial, trivial⟩

theorem a87097 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87097 ⟨trivial, a87096, trivial⟩

theorem a87098 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87098 ⟨trivial, a87097, trivial⟩

theorem a87099 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2177.g87099 ⟨trivial, a87098, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2177.g87100 ⟨a87099, a87095, trivial, trivial, trivial, trivial, trivial⟩

theorem a87101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87101 ⟨a87100, trivial, trivial⟩

theorem a87102 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2177.g87103 ⟨a87102, trivial, trivial, trivial⟩

theorem a87104 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2177.g87104 ⟨trivial, trivial, trivial⟩

theorem a87105 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87105 ⟨trivial, a87104, trivial⟩

theorem a87106 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2177.g87106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87107 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2177.g87107 ⟨a87106, a87105, trivial, trivial, a87103, trivial⟩

theorem a87108 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2177.g87108 ⟨a87107, a87101, trivial⟩

theorem a87109 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87109 ⟨trivial, a87108, trivial⟩

theorem a87110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87111 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87111 ⟨a87110, trivial, trivial⟩

theorem a87112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87113 ⟨a87112, trivial, trivial⟩

theorem a87114 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2177.g87114 ⟨trivial, a87113, trivial⟩

theorem a87115 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2177.g87116 ⟨a87115, a87114, a87111, trivial⟩

theorem a87117 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87118 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2177.g87118 ⟨a87117, trivial, trivial⟩

theorem a87119 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2177.g87119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2178.g87120 ⟨a87119, trivial, trivial⟩

theorem a87121 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87121 ⟨trivial, a87120, trivial⟩

theorem a87122 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2178.g87122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87123 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2178.g87123 ⟨a87122, a87121, a87118, trivial⟩

theorem a87124 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87124 ⟨trivial, a87123, trivial⟩

theorem a87125 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2178.g87125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87126 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2178.g87126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87127 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2178.g87127 ⟨trivial, trivial, trivial, trivial⟩

theorem a87128 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2178.g87128 ⟨trivial, trivial, trivial, a87127, trivial⟩

theorem a87129 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87129 ⟨trivial, a87128, trivial⟩

theorem a87130 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2178.g87130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87131 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2178.g87131 ⟨a87130, a87129, trivial, trivial, a87126, trivial, trivial, trivial, a87125, trivial⟩

theorem a87132 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2178.g87132 ⟨a87131, a87124, trivial, trivial, trivial, a87116, trivial⟩

theorem a87133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2178.g87133 ⟨a87132, a87109, a87094, trivial⟩

theorem a87134 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2178.g87134 ⟨trivial, trivial, trivial⟩

theorem a87135 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87135 ⟨trivial, a87134, trivial⟩

theorem a87136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2178.g87136 ⟨trivial, a87135, trivial, trivial, trivial⟩

theorem a87137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2178.g87137 ⟨a87136, trivial, trivial⟩

theorem a87138 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2178.g87138 ⟨trivial, trivial, trivial, trivial⟩

theorem a87139 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87139 ⟨trivial, a87138, trivial⟩

theorem a87140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2178.g87140 ⟨trivial, a87139, trivial, trivial, trivial, trivial⟩

theorem a87141 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2178.g87141 ⟨a87140, a87137, trivial⟩

theorem a87142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2178.g87142 ⟨trivial, trivial, trivial, trivial⟩

theorem a87143 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2178.g87143 ⟨trivial, trivial, trivial⟩

theorem a87144 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2178.g87144 ⟨trivial, a87143, trivial, trivial⟩

theorem a87145 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87145 ⟨trivial, a87144, trivial⟩

theorem a87146 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2178.g87146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87147 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2178.g87147 ⟨a87146, a87145, trivial, trivial, a87142, trivial⟩

theorem a87148 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2178.g87148 ⟨a87147, a87141, trivial⟩

theorem a87149 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2178.g87149 ⟨trivial, trivial, trivial⟩

theorem a87150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2178.g87150 ⟨trivial, trivial, trivial, trivial⟩

theorem a87151 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2178.g87151 ⟨trivial, trivial, trivial, trivial, trivial, a87150, trivial⟩

theorem a87152 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2178.g87152 ⟨a87151, a87149, trivial⟩

theorem a87153 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87153 ⟨trivial, a87152, trivial⟩

theorem a87154 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2178.g87154 ⟨trivial, trivial, trivial, trivial⟩

theorem a87155 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2178.g87155 ⟨trivial, a87154, trivial⟩

theorem a87156 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2178.g87156 ⟨trivial, a87155, trivial, trivial, trivial, trivial, trivial⟩

theorem a87157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2178.g87157 ⟨a87156, a87153, trivial, trivial, trivial, trivial⟩

theorem a87158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2178.g87158 ⟨a87157, trivial, trivial⟩

theorem a87159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2178.g87159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2179.g87160 ⟨a87159, trivial, trivial⟩

theorem a87161 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2179.g87161 ⟨trivial, trivial, trivial⟩

theorem a87162 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87162 ⟨trivial, a87161, trivial⟩

theorem a87163 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2179.g87163 ⟨trivial, a87162, trivial, trivial⟩

theorem a87164 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87164 ⟨trivial, a87163, trivial⟩

theorem a87165 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2179.g87165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87166 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2179.g87166 ⟨a87165, a87164, trivial, trivial, a87160, trivial⟩

theorem a87167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2179.g87167 ⟨a87166, a87158, trivial⟩

theorem a87168 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2179.g87168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2179.g87169 ⟨a87168, trivial, trivial⟩

theorem a87170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87170 ⟨trivial, a87169, trivial⟩

theorem a87171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2179.g87171 ⟨trivial, a87170, trivial, trivial⟩

theorem a87172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2179.g87172 ⟨trivial, trivial, trivial⟩

theorem a87173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87173 ⟨trivial, a87172, trivial⟩

theorem a87174 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2179.g87174 ⟨trivial, a87173, trivial, trivial⟩

theorem a87175 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2179.g87175 ⟨trivial, trivial, trivial⟩

theorem a87176 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87176 ⟨trivial, a87175, trivial⟩

theorem a87177 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2179.g87177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2179.g87178 ⟨a87177, a87176, trivial, trivial⟩

theorem a87179 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87179 ⟨trivial, a87178, trivial⟩

theorem a87180 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2179.g87180 ⟨trivial, a87179, a87174, trivial⟩

theorem a87181 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87181 ⟨trivial, a87180, trivial⟩

theorem a87182 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2179.g87182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87183 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2179.g87183 ⟨a87182, a87181, trivial, trivial, a87171, trivial⟩

theorem a87184 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2179.g87184 ⟨a87183, a87167, trivial⟩

theorem a87185 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87185 ⟨trivial, a87184, trivial⟩

theorem a87186 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2179.g87186 ⟨trivial, trivial, trivial, trivial⟩

theorem a87187 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2179.g87187 ⟨a87186, a87185, a87148, trivial⟩

theorem a87188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2179.g87188 ⟨trivial, trivial, trivial, trivial⟩

theorem a87189 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2179.g87189 ⟨a87188, trivial⟩

theorem a87190 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2179.g87190 ⟨trivial, a87189, trivial, trivial⟩

theorem a87191 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2179.g87191 ⟨trivial, trivial, a87190, trivial⟩

theorem a87192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2179.g87192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87193 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2179.g87193 ⟨a87192, trivial, trivial⟩

theorem a87194 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2179.g87194 ⟨trivial, a87193, trivial⟩

theorem a87195 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2179.g87195 ⟨trivial, a87194, trivial, trivial⟩

theorem a87196 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2179.g87196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2179.g87197 ⟨trivial, trivial, a87196, trivial⟩

theorem a87198 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2179.g87198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87199 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2179.g87199 ⟨a87198, trivial, a87197, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
