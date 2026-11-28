module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2476
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2477
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2478
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2479
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0617
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0618

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99040 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2476.g99040 ⟨trivial, trivial, trivial, trivial⟩

theorem a99041 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2476.g99041 ⟨a99040, a99039, a99009, trivial⟩

theorem a99042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99042 ⟨trivial, trivial, trivial⟩

theorem a99043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2476.g99043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2476.g99044 ⟨a99043, a99042, trivial, trivial⟩

theorem a99045 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2476.g99045 ⟨trivial, trivial, trivial, trivial⟩

theorem a99046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2476.g99046 ⟨trivial, a99045, trivial, trivial, trivial⟩

theorem a99047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2476.g99047 ⟨a99046, a99044, trivial⟩

theorem a99048 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2476.g99048 ⟨trivial, trivial, trivial, trivial⟩

theorem a99049 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99049 ⟨trivial, a99048, trivial⟩

theorem a99050 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2476.g99050 ⟨trivial, a99049, trivial, trivial, trivial⟩

theorem a99051 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2476.g99051 ⟨trivial, trivial, a99050, trivial⟩

theorem a99052 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2476.g99052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99053 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2476.g99053 ⟨a99052, a99051, trivial, trivial, trivial, trivial⟩

theorem a99054 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2476.g99054 ⟨a99053, a99047, trivial⟩

theorem a99055 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99055 ⟨trivial, trivial, trivial⟩

theorem a99056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2476.g99056 ⟨trivial, trivial, a99055, trivial⟩

theorem a99057 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99057 ⟨trivial, trivial, trivial⟩

theorem a99058 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99058 ⟨trivial, a99057, trivial⟩

theorem a99059 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2476.g99059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99060 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2476.g99060 ⟨a99059, a99058, trivial, trivial, trivial, a99056, trivial⟩

theorem a99061 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2476.g99061 ⟨a99060, a99054, trivial⟩

theorem a99062 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99062 ⟨trivial, a99061, trivial⟩

theorem a99063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2476.g99063 ⟨trivial, trivial, trivial, trivial⟩

theorem a99064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99064 ⟨trivial, a99063, trivial⟩

theorem a99065 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99065 ⟨trivial, a99064, trivial⟩

theorem a99066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2476.g99066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99067 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99067 ⟨trivial, a99066, trivial⟩

theorem a99068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99068 ⟨trivial, a99067, trivial⟩

theorem a99069 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99069 ⟨trivial, a99068, trivial⟩

theorem a99070 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2476.g99070 ⟨trivial, a99069, a99065, trivial⟩

theorem a99071 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2476.g99071 ⟨trivial, trivial, trivial, trivial⟩

theorem a99072 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2476.g99072 ⟨trivial, trivial, a99071, trivial⟩

theorem a99073 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2476.g99073 ⟨trivial, trivial, a99072, trivial, trivial⟩

theorem a99074 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2476.g99074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99075 ⟨trivial, trivial, trivial⟩

theorem a99076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2476.g99076 ⟨trivial, a99075, trivial⟩

theorem a99077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2476.g99077 ⟨trivial, a99076, trivial, trivial⟩

theorem a99078 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99078 ⟨trivial, trivial, trivial⟩

theorem a99079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2476.g99079 ⟨trivial, trivial, trivial⟩

theorem a99080 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99080 ⟨trivial, a99079, trivial⟩

theorem a99081 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2477.g99081 ⟨trivial, a99080, a99078, trivial⟩

theorem a99082 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99082 ⟨trivial, a99081, trivial⟩

theorem a99083 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2477.g99083 ⟨trivial, a99082, trivial, a99077, trivial⟩

theorem a99084 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99084 ⟨trivial, a99083, trivial⟩

theorem a99085 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2477.g99085 ⟨trivial, a99084, a99074, trivial⟩

theorem a99086 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2477.g99086 ⟨trivial, trivial, trivial⟩

theorem a99087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2477.g99087 ⟨trivial, trivial, trivial⟩

theorem a99088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99088 ⟨trivial, a99087, trivial⟩

theorem a99089 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99089 ⟨trivial, a99088, trivial⟩

theorem a99090 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2477.g99090 ⟨trivial, a99089, a99086, trivial⟩

theorem a99091 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99091 ⟨trivial, a99090, trivial⟩

theorem a99092 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2477.g99092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99093 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2477.g99093 ⟨a99092, trivial⟩

theorem a99094 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2477.g99094 ⟨a99093, trivial, trivial⟩

theorem a99095 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2477.g99095 ⟨trivial, a99094, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99096 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2477.g99096 ⟨a99095, a99091, a99085, a99073, trivial, trivial, trivial, a99070, trivial⟩

theorem a99097 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2477.g99097 ⟨a99096, a99062, a99041, a99002, trivial, trivial, a98993, trivial⟩

theorem a99098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2477.g99098 ⟨a99097, a98963, a98878, trivial⟩

theorem a99099 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2477.g99099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2477.g99100 ⟨a99099, trivial, trivial⟩

theorem a99101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2477.g99101 ⟨trivial, trivial, trivial⟩

theorem a99102 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99102 ⟨trivial, a99101, trivial⟩

theorem a99103 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2477.g99103 ⟨trivial, trivial, trivial⟩

theorem a99104 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2477.g99104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2477.g99105 ⟨a99104, a99103, trivial, trivial, trivial, trivial⟩

theorem a99106 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2477.g99106 ⟨a99105, a99102, trivial⟩

theorem a99107 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2477.g99107 ⟨trivial, trivial, a99106, trivial⟩

theorem a99108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2477.g99108 ⟨trivial, trivial, trivial⟩

theorem a99109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2477.g99109 ⟨a99108, trivial⟩

theorem a99110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99110 ⟨trivial, a99109, trivial⟩

theorem a99111 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99111 ⟨trivial, a99110, trivial⟩

theorem a99112 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2477.g99112 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99113 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2477.g99113 ⟨a99112, a99111, trivial⟩

theorem a99114 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99114 ⟨trivial, a99113, trivial⟩

theorem a99115 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2477.g99115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99116 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2477.g99116 ⟨a99115, a99114, a99107, a99100, trivial⟩

theorem a99117 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2477.g99117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99118 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2477.g99118 ⟨a99117, trivial, trivial⟩

theorem a99119 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2477.g99119 ⟨trivial, a99118, trivial⟩

theorem a99120 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2478.g99120 ⟨trivial, a99119, trivial, trivial⟩

theorem a99121 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2478.g99121 ⟨trivial, trivial, trivial, trivial⟩

theorem a99122 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99122 ⟨a99121, trivial⟩

theorem a99123 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2478.g99123 ⟨trivial, a99122, trivial, trivial⟩

theorem a99124 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2478.g99124 ⟨trivial, trivial, a99123, trivial, trivial, trivial, trivial⟩

theorem a99125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2478.g99125 ⟨a99124, a99120, trivial, trivial⟩

theorem a99126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2478.g99126 ⟨a99125, trivial, trivial⟩

theorem a99127 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2478.g99127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99128 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2478.g99128 ⟨a99127, trivial, trivial, trivial, trivial, trivial⟩

theorem a99129 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2478.g99129 ⟨a99128, a99126, trivial⟩

theorem a99130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2478.g99130 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2478.g99131 ⟨a99130, trivial, trivial⟩

theorem a99132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2478.g99132 ⟨trivial, a99131, trivial⟩

theorem a99133 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99133 ⟨a99132, trivial⟩

theorem a99134 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2478.g99134 ⟨trivial, trivial, trivial⟩

theorem a99135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2478.g99135 ⟨trivial, trivial, a99134, trivial⟩

theorem a99136 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2478.g99136 ⟨trivial, trivial, trivial⟩

theorem a99137 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2478.g99137 ⟨trivial, trivial, trivial, trivial⟩

theorem a99138 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2478.g99138 ⟨trivial, a99137, trivial⟩

theorem a99139 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2478.g99139 ⟨trivial, a99138, trivial⟩

theorem a99140 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2478.g99140 ⟨trivial, a99139, a99136, trivial⟩

theorem a99141 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2478.g99141 ⟨trivial, trivial, trivial, trivial⟩

theorem a99142 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99142 ⟨a99141, trivial⟩

theorem a99143 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2478.g99143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99144 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2478.g99144 ⟨trivial, trivial, trivial, trivial⟩

theorem a99145 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2478.g99145 ⟨trivial, trivial, a99144, trivial, trivial, trivial, trivial, a99143, trivial⟩

theorem a99146 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2478.g99146 ⟨a99145, a99142, a99140, trivial, trivial, a99135, trivial⟩

theorem a99147 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2478.g99147 ⟨a99146, a99133, a99129, trivial⟩

theorem a99148 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2478.g99148 ⟨trivial, trivial, trivial, trivial⟩

theorem a99149 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2478.g99149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2478.g99150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99151 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2478.g99151 ⟨a99150, a99149, trivial⟩

theorem a99152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99152 ⟨a99151, trivial⟩

theorem a99153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2478.g99153 ⟨trivial, a99152, trivial⟩

theorem a99154 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2478.g99154 ⟨trivial, trivial, trivial⟩

theorem a99155 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99155 ⟨a99154, trivial⟩

theorem a99156 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2478.g99156 ⟨trivial, a99155, trivial, trivial, trivial⟩

theorem a99157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2478.g99157 ⟨a99156, a99153, a99148, trivial⟩

theorem a99158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2478.g99158 ⟨a99157, trivial⟩

theorem a99159 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2478.g99159 ⟨trivial, trivial, trivial⟩

theorem a99160 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99160 ⟨trivial, a99159, trivial⟩

theorem a99161 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2479.g99161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99162 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2479.g99162 ⟨a99161, a99160, trivial, trivial⟩

theorem a99163 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99163 ⟨trivial, a99162, trivial⟩

theorem a99164 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2479.g99164 ⟨trivial, a99163, trivial, trivial⟩

theorem a99165 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2479.g99165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99166 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2479.g99166 ⟨a99165, trivial⟩

theorem a99167 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2479.g99167 ⟨trivial, a99166, trivial, trivial⟩

theorem a99168 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2479.g99168 ⟨trivial, trivial, a99167, trivial, trivial, trivial, trivial⟩

theorem a99169 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2479.g99169 ⟨a99168, a99164, trivial, trivial⟩

theorem a99170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2479.g99170 ⟨a99169, a99158, trivial⟩

theorem a99171 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2479.g99171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2479.g99172 ⟨a99171, trivial, trivial⟩

theorem a99173 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2479.g99173 ⟨trivial, trivial, trivial⟩

theorem a99174 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99174 ⟨trivial, a99173, trivial⟩

theorem a99175 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2479.g99175 ⟨trivial, trivial, trivial, trivial⟩

theorem a99176 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2479.g99176 ⟨trivial, trivial, a99175, trivial, trivial, trivial, trivial⟩

theorem a99177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2479.g99177 ⟨a99176, a99174, trivial, trivial, a99172, trivial⟩

theorem a99178 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2479.g99178 ⟨a99177, a99170, trivial⟩

theorem a99179 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2479.g99179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99180 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2479.g99180 ⟨a99179, trivial, trivial⟩

theorem a99181 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99181 ⟨trivial, a99180, trivial⟩

theorem a99182 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99182 ⟨trivial, a99181, trivial⟩

theorem a99183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2479.g99183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99184 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2479.g99184 ⟨a99183, a99182, trivial, trivial, trivial⟩

theorem a99185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2479.g99185 ⟨a99184, trivial, trivial⟩

theorem a99186 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2479.g99186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2479.g99187 ⟨a99186, trivial, trivial⟩

theorem a99188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2479.g99188 ⟨trivial, trivial, trivial⟩

theorem a99189 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2479.g99189 ⟨trivial, a99188, trivial, trivial⟩

theorem a99190 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99190 ⟨trivial, a99189, trivial⟩

theorem a99191 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99191 ⟨trivial, a99190, trivial⟩

theorem a99192 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2479.g99192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99193 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2479.g99193 ⟨a99192, a99191, trivial, trivial, a99187, trivial⟩

theorem a99194 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2479.g99194 ⟨a99193, a99185, trivial⟩

theorem a99195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2479.g99195 ⟨trivial, trivial, trivial, trivial⟩

theorem a99196 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2479.g99196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99197 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2479.g99197 ⟨a99196, trivial, trivial, trivial, a99195, trivial⟩

theorem a99198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2479.g99198 ⟨a99197, a99194, trivial⟩

theorem a99199 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2479.g99199 ⟨trivial, a99198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
