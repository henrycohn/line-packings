module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1076
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1077
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1078
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1079
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0268

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43040 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1076.g43040 ⟨trivial, trivial, trivial, trivial⟩

theorem a43041 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1076.g43041 ⟨trivial, trivial, trivial⟩

theorem a43042 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1076.g43042 ⟨trivial, trivial, a43041, trivial⟩

theorem a43043 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43043 ⟨trivial, a43042, trivial⟩

theorem a43044 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1076.g43044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43045 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1076.g43045 ⟨a43044, a43043, trivial, trivial, trivial, a43040, trivial⟩

theorem a43046 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1076.g43046 ⟨a43045, a43039, trivial, trivial⟩

theorem a43047 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43047 ⟨trivial, a43046, trivial⟩

theorem a43048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1076.g43048 ⟨trivial, trivial, trivial⟩

theorem a43049 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43049 ⟨trivial, a43048, trivial⟩

theorem a43050 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1076.g43050 ⟨trivial, a43049, trivial, trivial⟩

theorem a43051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1076.g43051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43052 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1076.g43052 ⟨a43051, trivial, trivial⟩

theorem a43053 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43053 ⟨trivial, a43052, trivial⟩

theorem a43054 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1076.g43054 ⟨trivial, trivial, a43053, trivial⟩

theorem a43055 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43055 ⟨trivial, a43054, trivial⟩

theorem a43056 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1076.g43056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43057 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1076.g43057 ⟨a43056, a43055, trivial, trivial, trivial⟩

theorem a43058 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43058 ⟨trivial, a43057, trivial⟩

theorem a43059 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1076.g43059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43060 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1076.g43060 ⟨a43059, a43058, trivial, trivial, trivial, trivial, a43050, trivial⟩

theorem a43061 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1076.g43061 ⟨a43060, a43047, a43027, trivial, trivial, a43026, trivial⟩

theorem a43062 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1076.g43062 ⟨a43061, a43016, a42984, trivial⟩

theorem a43063 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1076.g43063 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1076.g43064 ⟨a43063, trivial, trivial, trivial, trivial⟩

theorem a43065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1076.g43065 ⟨a43064, trivial, trivial⟩

theorem a43066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1076.g43066 ⟨trivial, trivial, trivial, trivial⟩

theorem a43067 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1076.g43067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43068 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1076.g43068 ⟨a43067, trivial, trivial, trivial, a43066, trivial⟩

theorem a43069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1076.g43069 ⟨a43068, a43065, trivial⟩

theorem a43070 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1076.g43070 ⟨trivial, trivial, trivial, trivial⟩

theorem a43071 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1076.g43071 ⟨a43070, trivial, a43069, trivial⟩

theorem a43072 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1076.g43072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43073 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1076.g43073 ⟨a43072, trivial⟩

theorem a43074 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1076.g43074 ⟨trivial, a43073, trivial, trivial, trivial, trivial⟩

theorem a43075 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1076.g43075 ⟨a43074, trivial, trivial, trivial⟩

theorem a43076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1076.g43076 ⟨a43075, trivial, trivial⟩

theorem a43077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1076.g43077 ⟨trivial, a43076, trivial⟩

theorem a43078 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1076.g43078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43079 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1076.g43079 ⟨a43078, trivial, trivial, trivial, trivial⟩

theorem a43080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1077.g43080 ⟨a43079, a43077, trivial⟩

theorem a43081 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1077.g43081 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1077.g43082 ⟨a43081, a43080, trivial⟩

theorem a43083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1077.g43083 ⟨trivial, trivial, trivial⟩

theorem a43084 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1077.g43084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1077.g43085 ⟨a43084, trivial, trivial, trivial, trivial⟩

theorem a43086 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1077.g43086 ⟨a43085, a43083, trivial⟩

theorem a43087 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1077.g43087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43088 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1077.g43088 ⟨a43087, a43086, trivial⟩

theorem a43089 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43089 ⟨trivial, a43088, trivial⟩

theorem a43090 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1077.g43090 ⟨trivial, trivial, trivial, trivial⟩

theorem a43091 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1077.g43091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1077.g43092 ⟨a43091, trivial, trivial⟩

theorem a43093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43093 ⟨trivial, a43092, trivial⟩

theorem a43094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1077.g43094 ⟨trivial, a43093, trivial, trivial⟩

theorem a43095 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43095 ⟨trivial, a43094, trivial⟩

theorem a43096 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43096 ⟨trivial, a43095, trivial⟩

theorem a43097 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1077.g43097 ⟨trivial, a43096, trivial, trivial⟩

theorem a43098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1077.g43098 ⟨trivial, trivial, trivial⟩

theorem a43099 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1077.g43099 ⟨trivial, trivial, a43098, trivial⟩

theorem a43100 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43100 ⟨trivial, a43099, trivial⟩

theorem a43101 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1077.g43101 ⟨trivial, trivial, trivial, trivial⟩

theorem a43102 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43102 ⟨trivial, a43101, trivial⟩

theorem a43103 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1077.g43103 ⟨trivial, a43102, trivial, trivial, trivial⟩

theorem a43104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1077.g43104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43105 ⟨trivial, a43104, trivial⟩

theorem a43106 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1077.g43106 ⟨trivial, a43105, a43103, trivial⟩

theorem a43107 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1077.g43107 ⟨a43106, trivial⟩

theorem a43108 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1077.g43108 ⟨trivial, a43107, trivial, trivial⟩

theorem a43109 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1077.g43109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43110 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43110 ⟨trivial, a43109, trivial⟩

theorem a43111 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 159 Block1077.g43111 ⟨trivial, a43110, a43108, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43112 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1077.g43112 ⟨a43111, a43100, a43097, trivial, trivial, a43090, trivial⟩

theorem a43113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1077.g43113 ⟨a43112, a43089, trivial, trivial, a43082, trivial⟩

theorem a43114 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1077.g43114 ⟨a43113, trivial, trivial⟩

theorem a43115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1077.g43115 ⟨trivial, trivial, trivial, trivial⟩

theorem a43116 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1077.g43116 ⟨trivial, trivial, trivial⟩

theorem a43117 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1077.g43117 ⟨a43116, trivial⟩

theorem a43118 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1077.g43118 ⟨trivial, trivial, trivial⟩

theorem a43119 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1077.g43119 ⟨trivial, a43118, trivial⟩

theorem a43120 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43120 ⟨trivial, a43119, trivial⟩

theorem a43121 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1078.g43121 ⟨trivial, trivial, trivial, trivial⟩

theorem a43122 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43122 ⟨trivial, a43121, trivial⟩

theorem a43123 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43123 ⟨trivial, a43122, trivial⟩

theorem a43124 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block1078.g43124 ⟨trivial, trivial, a43123, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43125 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 47 Block1078.g43125 ⟨a43124, trivial, a43120, trivial, trivial, trivial, trivial, trivial⟩

theorem a43126 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1078.g43126 ⟨a43125, a43117, trivial, trivial, a43115, trivial⟩

theorem a43127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1078.g43127 ⟨a43126, trivial, trivial⟩

theorem a43128 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43128 ⟨trivial, a43127, trivial⟩

theorem a43129 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1078.g43129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1078.g43130 ⟨a43129, trivial, trivial, trivial, trivial⟩

theorem a43131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1078.g43131 ⟨a43130, trivial, trivial⟩

theorem a43132 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1078.g43132 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1078.g43133 ⟨a43132, a43131, trivial⟩

theorem a43134 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43134 ⟨trivial, a43133, trivial⟩

theorem a43135 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1078.g43135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43136 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1078.g43136 ⟨a43135, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43137 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1078.g43137 ⟨a43136, a43134, trivial, trivial⟩

theorem a43138 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1078.g43138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43139 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1078.g43139 ⟨a43138, trivial, trivial⟩

theorem a43140 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1078.g43140 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43141 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1078.g43141 ⟨a43140, trivial, trivial⟩

theorem a43142 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43142 ⟨trivial, a43141, trivial⟩

theorem a43143 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1078.g43143 ⟨trivial, a43142, a43139, trivial⟩

theorem a43144 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1078.g43144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43145 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1078.g43145 ⟨a43144, trivial, trivial, trivial, trivial⟩

theorem a43146 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1078.g43146 ⟨a43145, trivial, trivial⟩

theorem a43147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1078.g43147 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1078.g43148 ⟨a43147, a43146, trivial⟩

theorem a43149 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43149 ⟨trivial, a43148, trivial⟩

theorem a43150 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1078.g43150 ⟨trivial, trivial, trivial, trivial⟩

theorem a43151 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43151 ⟨trivial, a43150, trivial⟩

theorem a43152 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1078.g43152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43153 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1078.g43153 ⟨a43152, a43151, trivial, trivial, trivial, trivial, trivial⟩

theorem a43154 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1078.g43154 ⟨a43153, a43149, trivial, trivial⟩

theorem a43155 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43155 ⟨trivial, a43154, trivial⟩

theorem a43156 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1078.g43156 ⟨trivial, trivial, trivial⟩

theorem a43157 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1078.g43157 ⟨trivial, a43156, trivial, trivial, trivial⟩

theorem a43158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1078.g43158 ⟨trivial, trivial, trivial⟩

theorem a43159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1078.g43159 ⟨trivial, a43158, trivial⟩

theorem a43160 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1079.g43160 ⟨trivial, a43159, trivial, trivial⟩

theorem a43161 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43161 ⟨trivial, a43160, trivial⟩

theorem a43162 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1079.g43162 ⟨trivial, a43161, trivial, trivial⟩

theorem a43163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1079.g43163 ⟨trivial, trivial, trivial, trivial⟩

theorem a43164 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43164 ⟨trivial, a43163, trivial⟩

theorem a43165 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1079.g43165 ⟨trivial, a43164, trivial, trivial, trivial⟩

theorem a43166 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43166 ⟨trivial, a43165, trivial⟩

theorem a43167 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1079.g43167 ⟨trivial, trivial, trivial, trivial⟩

theorem a43168 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block1079.g43168 ⟨trivial, trivial, a43167, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43169 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1079.g43169 ⟨a43168, a43166, a43162, trivial, trivial, trivial, trivial, a43157, trivial⟩

theorem a43170 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1079.g43170 ⟨a43169, a43155, a43143, trivial, trivial, a43137, trivial⟩

theorem a43171 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1079.g43171 ⟨a43170, a43128, a43114, trivial⟩

theorem a43172 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1079.g43172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43173 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1079.g43173 ⟨a43172, trivial, trivial, trivial⟩

theorem a43174 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43174 ⟨trivial, a43173, trivial⟩

theorem a43175 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1079.g43175 ⟨a43174, a43171, trivial⟩

theorem a43176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1079.g43176 ⟨trivial, trivial, trivial⟩

theorem a43177 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1079.g43177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43178 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1079.g43178 ⟨trivial, trivial, trivial⟩

theorem a43179 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43179 ⟨trivial, a43178, trivial⟩

theorem a43180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43180 ⟨trivial, a43179, trivial⟩

theorem a43181 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1079.g43181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43182 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1079.g43182 ⟨a43181, a43180, a43177, trivial, trivial, a43176, trivial⟩

theorem a43183 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1079.g43183 ⟨a43182, trivial, trivial⟩

theorem a43184 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1079.g43184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43185 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1079.g43185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43186 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1079.g43186 ⟨trivial, trivial, trivial⟩

theorem a43187 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43187 ⟨trivial, a43186, trivial⟩

theorem a43188 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1079.g43188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43189 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block1079.g43189 ⟨a43188, a43187, a43185, trivial, trivial, trivial, trivial⟩

theorem a43190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1079.g43190 ⟨a43189, trivial, trivial⟩

theorem a43191 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43191 ⟨trivial, a43190, trivial⟩

theorem a43192 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1079.g43192 ⟨trivial, trivial, trivial, trivial⟩

theorem a43193 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1079.g43193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43194 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1079.g43194 ⟨trivial, trivial, trivial, trivial⟩

theorem a43195 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1079.g43195 ⟨trivial, a43194, trivial⟩

theorem a43196 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1079.g43196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43197 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1079.g43197 ⟨a43196, a43195, trivial, a43193, trivial, trivial, trivial, a43192, trivial⟩

theorem a43198 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1079.g43198 ⟨a43197, a43191, a43184, a43183, trivial⟩

theorem a43199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1079.g43199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
