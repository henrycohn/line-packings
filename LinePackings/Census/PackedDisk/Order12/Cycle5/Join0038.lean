module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0152
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0153
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0154
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0155
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0037

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a6080 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0152.g6080 ⟨trivial, trivial, trivial, trivial⟩

theorem a6081 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0152.g6081 ⟨trivial, trivial, trivial, trivial⟩

theorem a6082 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0152.g6082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6081, trivial⟩

theorem a6083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0152.g6083 ⟨a6082, a6080, trivial, trivial, trivial, trivial⟩

theorem a6084 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0152.g6084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6085 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0152.g6085 ⟨a6084, trivial, trivial, trivial, trivial, trivial⟩

theorem a6086 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6086 ⟨trivial, a6085, trivial⟩

theorem a6087 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0152.g6087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6088 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0152.g6088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6087, trivial⟩

theorem a6089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0152.g6089 ⟨a6088, a6086, trivial, a6083, trivial⟩

theorem a6090 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0152.g6090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6091 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6091 ⟨trivial, a6090, trivial⟩

theorem a6092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0152.g6092 ⟨trivial, a6091, trivial, trivial, trivial, trivial⟩

theorem a6093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0152.g6093 ⟨trivial, trivial, trivial, trivial, a6092, trivial⟩

theorem a6094 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0152.g6094 ⟨a6093, a6089, trivial⟩

theorem a6095 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0152.g6095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6096 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6096 ⟨trivial, a6095, trivial⟩

theorem a6097 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0152.g6097 ⟨trivial, a6096, trivial, trivial, trivial, trivial⟩

theorem a6098 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0152.g6098 ⟨trivial, trivial, trivial⟩

theorem a6099 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0152.g6099 ⟨trivial, a6098, trivial, trivial, trivial, trivial⟩

theorem a6100 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6100 ⟨trivial, a6099, trivial⟩

theorem a6101 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0152.g6101 ⟨trivial, a6100, a6097, trivial⟩

theorem a6102 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0152.g6102 ⟨trivial, trivial, trivial, trivial⟩

theorem a6103 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6103 ⟨trivial, a6102, trivial⟩

theorem a6104 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0152.g6104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6105 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0152.g6105 ⟨a6104, a6103, trivial, trivial, trivial, a6101, trivial⟩

theorem a6106 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0152.g6106 ⟨a6105, trivial, a6094, trivial⟩

theorem a6107 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0152.g6107 ⟨trivial, trivial, trivial, trivial⟩

theorem a6108 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0152.g6108 ⟨trivial, trivial, trivial, a6107, trivial⟩

theorem a6109 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0152.g6109 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6110 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0152.g6110 ⟨a6109, a6108, trivial⟩

theorem a6111 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0152.g6111 ⟨trivial, trivial, trivial⟩

theorem a6112 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0152.g6112 ⟨trivial, trivial, trivial⟩

theorem a6113 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6113 ⟨trivial, a6112, trivial⟩

theorem a6114 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6114 ⟨trivial, a6113, trivial⟩

theorem a6115 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0152.g6115 ⟨trivial, trivial, trivial⟩

theorem a6116 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0152.g6116 ⟨trivial, a6115, trivial⟩

theorem a6117 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0152.g6117 ⟨trivial, a6116, a6114, a6111, trivial⟩

theorem a6118 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0152.g6118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0152.g6119 ⟨trivial, trivial, trivial, a6118, trivial⟩

theorem a6120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0153.g6120 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6121 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0153.g6121 ⟨a6120, a6119, trivial⟩

theorem a6122 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0153.g6122 ⟨trivial, trivial, trivial, trivial⟩

theorem a6123 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0153.g6123 ⟨trivial, trivial, trivial, trivial, a6122, trivial⟩

theorem a6124 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0153.g6124 ⟨a6123, a6121, trivial⟩

theorem a6125 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6125 ⟨trivial, a6124, trivial⟩

theorem a6126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0153.g6126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0153.g6127 ⟨trivial, trivial, trivial, trivial, a6126, trivial⟩

theorem a6128 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0153.g6128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6129 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6129 ⟨trivial, a6128, trivial⟩

theorem a6130 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0153.g6130 ⟨trivial, a6129, a6127, trivial⟩

theorem a6131 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0153.g6131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6132 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0153.g6132 ⟨trivial, trivial, a6131, trivial⟩

theorem a6133 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6133 ⟨trivial, a6132, trivial⟩

theorem a6134 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0153.g6134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6135 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0153.g6135 ⟨a6134, a6133, trivial, a6130, trivial⟩

theorem a6136 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0153.g6136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0153.g6137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6138 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0153.g6138 ⟨trivial, trivial, a6137, trivial⟩

theorem a6139 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0153.g6139 ⟨trivial, trivial, a6138, trivial⟩

theorem a6140 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6140 ⟨trivial, a6139, trivial⟩

theorem a6141 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0153.g6141 ⟨trivial, trivial, trivial, trivial⟩

theorem a6142 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0153.g6142 ⟨trivial, trivial, trivial, a6141, trivial⟩

theorem a6143 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0153.g6143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6142, trivial⟩

theorem a6144 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0153.g6144 ⟨a6143, a6140, trivial, a6136, trivial, trivial, trivial, a6135, trivial⟩

theorem a6145 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0153.g6145 ⟨a6144, a6125, a6117, a6110, trivial, trivial, a6106, trivial⟩

theorem a6146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0153.g6146 ⟨a6145, a6079, trivial, trivial⟩

theorem a6147 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0153.g6147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6148 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0153.g6148 ⟨a6147, trivial, trivial, trivial⟩

theorem a6149 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6149 ⟨trivial, a6148, trivial⟩

theorem a6150 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0153.g6150 ⟨a6149, a6146, trivial⟩

theorem a6151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0153.g6151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6152 ⟨trivial, a6151, trivial⟩

theorem a6153 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6153 ⟨trivial, a6152, trivial⟩

theorem a6154 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6154 ⟨trivial, a6153, trivial⟩

theorem a6155 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0153.g6155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0153.g6156 ⟨a6155, trivial, trivial, trivial, a6154, trivial⟩

theorem a6157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0153.g6157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6158 ⟨trivial, a6157, trivial⟩

theorem a6159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0153.g6159 ⟨trivial, a6158, trivial⟩

theorem a6160 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6160 ⟨trivial, a6159, trivial⟩

theorem a6161 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0154.g6161 ⟨trivial, trivial, trivial, trivial, trivial, a6160, trivial⟩

theorem a6162 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0154.g6162 ⟨a6161, a6156, trivial⟩

theorem a6163 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0154.g6163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0154.g6164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6165 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6165 ⟨trivial, a6164, trivial⟩

theorem a6166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0154.g6166 ⟨trivial, a6165, trivial, a6163, trivial⟩

theorem a6167 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6167 ⟨trivial, a6166, trivial⟩

theorem a6168 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0154.g6168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6169 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0154.g6169 ⟨a6168, trivial, a6167, trivial⟩

theorem a6170 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0154.g6170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6171 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6171 ⟨trivial, a6170, trivial⟩

theorem a6172 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0154.g6172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0154.g6173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6174 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0154.g6174 ⟨trivial, trivial, trivial, a6173, trivial⟩

theorem a6175 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6175 ⟨trivial, a6174, trivial⟩

theorem a6176 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0154.g6176 ⟨trivial, trivial, a6175, trivial⟩

theorem a6177 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6177 ⟨trivial, a6176, trivial⟩

theorem a6178 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0154.g6178 ⟨trivial, trivial, trivial⟩

theorem a6179 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0154.g6179 ⟨trivial, trivial, a6178, trivial⟩

theorem a6180 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0154.g6180 ⟨trivial, trivial, trivial, trivial⟩

theorem a6181 : GoodAt (mkPar 12 5) tab12 [8, 8, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0154.g6181 ⟨a6180, trivial⟩

theorem a6182 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0154.g6182 ⟨a6181, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6179, trivial⟩

theorem a6183 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 102 Block0154.g6183 ⟨a6182, a6177, trivial, trivial, a6172, a6171, trivial, trivial, a6169, trivial⟩

theorem a6184 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0154.g6184 ⟨a6183, trivial, a6162, trivial, trivial⟩

theorem a6185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0154.g6185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6186 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6186 ⟨trivial, a6185, trivial⟩

theorem a6187 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0154.g6187 ⟨trivial, a6186, trivial, trivial⟩

theorem a6188 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6188 ⟨trivial, a6187, trivial⟩

theorem a6189 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0154.g6189 ⟨trivial, trivial, trivial⟩

theorem a6190 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6190 ⟨trivial, a6189, trivial⟩

theorem a6191 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0154.g6191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6192 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0154.g6192 ⟨a6191, a6190, trivial, trivial, trivial⟩

theorem a6193 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0154.g6193 ⟨trivial, trivial, a6192, trivial⟩

theorem a6194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0154.g6194 ⟨trivial, trivial, trivial⟩

theorem a6195 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6195 ⟨trivial, a6194, trivial⟩

theorem a6196 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0154.g6196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6197 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0154.g6197 ⟨a6196, a6195, trivial, trivial, trivial⟩

theorem a6198 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0154.g6198 ⟨trivial, a6197, trivial⟩

theorem a6199 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0154.g6199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6200 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0155.g6200 ⟨a6199, a6198, a6193, trivial⟩

theorem a6201 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0155.g6201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6202 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0155.g6202 ⟨a6201, trivial, trivial, trivial⟩

theorem a6203 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0155.g6203 ⟨trivial, trivial, a6202, trivial⟩

theorem a6204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0155.g6204 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6205 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6206 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0155.g6206 ⟨a6205, trivial, a6204, trivial⟩

theorem a6207 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0155.g6208 ⟨a6207, trivial, trivial, trivial, trivial⟩

theorem a6209 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0155.g6210 ⟨a6209, trivial, trivial, a6208, trivial⟩

theorem a6211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0155.g6211 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6212 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0155.g6212 ⟨a6211, a6210, trivial⟩

theorem a6213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0155.g6213 ⟨trivial, trivial, trivial, trivial⟩

theorem a6214 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0155.g6214 ⟨trivial, trivial, trivial, trivial, a6213, trivial⟩

theorem a6215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0155.g6215 ⟨a6214, a6212, trivial⟩

theorem a6216 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0155.g6216 ⟨trivial, a6215, trivial⟩

theorem a6217 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0155.g6218 ⟨trivial, trivial, trivial, trivial, a6217, trivial⟩

theorem a6219 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0155.g6219 ⟨trivial, a6218, trivial⟩

theorem a6220 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6221 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0155.g6221 ⟨a6220, trivial, a6219, trivial⟩

theorem a6222 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0155.g6222 ⟨trivial, trivial, trivial, trivial⟩

theorem a6223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0155.g6223 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6224 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0155.g6224 ⟨trivial, trivial, a6223, trivial⟩

theorem a6225 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0155.g6225 ⟨trivial, trivial, a6224, trivial⟩

theorem a6226 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0155.g6226 ⟨trivial, a6225, trivial⟩

theorem a6227 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0155.g6227 ⟨trivial, trivial, trivial, trivial⟩

theorem a6228 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0155.g6228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6227, trivial⟩

theorem a6229 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0155.g6229 ⟨a6228, a6226, trivial, trivial, a6222, trivial, trivial, a6221, trivial⟩

theorem a6230 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0155.g6230 ⟨a6229, a6216, a6206, trivial, trivial⟩

theorem a6231 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0155.g6231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6232 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0155.g6232 ⟨trivial, a6231, trivial⟩

theorem a6233 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0155.g6233 ⟨a6232, a6230, trivial⟩

theorem a6234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0155.g6234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6235 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0155.g6235 ⟨trivial, trivial, a6234, trivial⟩

theorem a6236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0155.g6236 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0155.g6237 ⟨trivial, trivial, trivial, a6236, trivial⟩

theorem a6238 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0155.g6238 ⟨trivial, a6237, trivial⟩

theorem a6239 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0155.g6239 ⟨trivial, trivial, a6238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
