module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1752
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1753
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1754
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1755
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0437

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70080 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70080 ⟨trivial, a70079, trivial⟩

theorem a70081 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1752.g70081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70082 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1752.g70082 ⟨a70081, a70080, a70077, a70072, trivial, trivial, a70070, trivial⟩

theorem a70083 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1752.g70083 ⟨a70082, a70067, trivial, trivial, a70062, trivial⟩

theorem a70084 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1752.g70084 ⟨a70083, a70058, trivial⟩

theorem a70085 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1752.g70085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1752.g70086 ⟨a70085, trivial, trivial, trivial⟩

theorem a70087 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1752.g70087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1752.g70088 ⟨a70087, trivial, trivial, trivial⟩

theorem a70089 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1752.g70089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70090 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1752.g70090 ⟨a70089, trivial, a70088, trivial⟩

theorem a70091 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70091 ⟨trivial, a70090, trivial⟩

theorem a70092 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70092 ⟨trivial, a70091, trivial⟩

theorem a70093 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1752.g70093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70094 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70094 ⟨trivial, a70093, trivial⟩

theorem a70095 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70095 ⟨trivial, a70094, trivial⟩

theorem a70096 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1752.g70096 ⟨trivial, trivial, a70095, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1752.g70097 ⟨a70096, a70092, trivial, trivial, trivial, a70086, trivial⟩

theorem a70098 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1752.g70098 ⟨a70097, trivial, trivial⟩

theorem a70099 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1752.g70099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1752.g70100 ⟨a70099, trivial, trivial, trivial⟩

theorem a70101 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1752.g70101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1752.g70102 ⟨a70101, trivial, trivial, trivial, a70100, trivial⟩

theorem a70103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1752.g70103 ⟨a70102, a70098, trivial⟩

theorem a70104 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70104 ⟨trivial, a70103, trivial⟩

theorem a70105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1752.g70105 ⟨trivial, trivial, trivial, trivial⟩

theorem a70106 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1752.g70106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70107 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1752.g70107 ⟨trivial, trivial, trivial, trivial⟩

theorem a70108 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70108 ⟨trivial, a70107, trivial⟩

theorem a70109 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1752.g70109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1752.g70110 ⟨a70109, a70108, a70106, trivial, trivial, trivial, a70105, trivial⟩

theorem a70111 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1752.g70111 ⟨a70110, trivial, trivial⟩

theorem a70112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1752.g70112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1752.g70113 ⟨a70112, trivial, trivial⟩

theorem a70114 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70114 ⟨trivial, a70113, trivial⟩

theorem a70115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1752.g70115 ⟨trivial, trivial, trivial, trivial⟩

theorem a70116 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1752.g70116 ⟨trivial, trivial, trivial, trivial⟩

theorem a70117 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1752.g70117 ⟨trivial, a70116, trivial⟩

theorem a70118 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1752.g70118 ⟨trivial, a70117, trivial, trivial, trivial, trivial, a70115, trivial⟩

theorem a70119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1752.g70119 ⟨a70118, a70114, a70111, trivial⟩

theorem a70120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70120 ⟨trivial, trivial, trivial, trivial⟩

theorem a70121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70121 ⟨trivial, a70120, trivial⟩

theorem a70122 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1753.g70122 ⟨trivial, a70121, trivial, trivial⟩

theorem a70123 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70123 ⟨trivial, a70122, trivial⟩

theorem a70124 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1753.g70124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1753.g70125 ⟨a70124, trivial, trivial, trivial⟩

theorem a70126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70126 ⟨trivial, a70125, trivial⟩

theorem a70127 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1753.g70127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70128 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1753.g70128 ⟨a70127, a70126, trivial, trivial⟩

theorem a70129 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1753.g70129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70130 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1753.g70130 ⟨a70129, a70128, trivial⟩

theorem a70131 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70131 ⟨trivial, a70130, trivial⟩

theorem a70132 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1753.g70132 ⟨trivial, a70131, a70123, trivial⟩

theorem a70133 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1753.g70133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70134 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1753.g70134 ⟨a70133, trivial, trivial⟩

theorem a70135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1753.g70135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1753.g70136 ⟨a70135, trivial, trivial⟩

theorem a70137 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70137 ⟨trivial, a70136, trivial⟩

theorem a70138 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1753.g70138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70139 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1753.g70139 ⟨a70138, a70137, a70134, trivial⟩

theorem a70140 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70140 ⟨trivial, a70139, trivial⟩

theorem a70141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70141 ⟨trivial, trivial, trivial, trivial⟩

theorem a70142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70142 ⟨trivial, a70141, trivial⟩

theorem a70143 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1753.g70143 ⟨trivial, a70142, trivial, trivial⟩

theorem a70144 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70144 ⟨trivial, trivial, trivial, trivial⟩

theorem a70145 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70145 ⟨trivial, a70144, trivial⟩

theorem a70146 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1753.g70146 ⟨trivial, a70145, trivial, a70143, trivial⟩

theorem a70147 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70147 ⟨trivial, trivial, trivial, trivial⟩

theorem a70148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70148 ⟨trivial, trivial, trivial, trivial⟩

theorem a70149 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70149 ⟨trivial, a70148, trivial⟩

theorem a70150 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1753.g70150 ⟨trivial, a70149, trivial, trivial, trivial⟩

theorem a70151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1753.g70151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70152 ⟨trivial, a70151, trivial⟩

theorem a70153 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1753.g70153 ⟨trivial, a70152, a70150, trivial⟩

theorem a70154 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70154 ⟨trivial, a70153, trivial⟩

theorem a70155 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1753.g70155 ⟨trivial, a70154, a70147, trivial⟩

theorem a70156 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1753.g70156 ⟨trivial, trivial, trivial, trivial⟩

theorem a70157 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1753.g70157 ⟨trivial, trivial, trivial, a70156, trivial⟩

theorem a70158 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1753.g70158 ⟨trivial, a70157, trivial⟩

theorem a70159 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1753.g70159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70160 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1754.g70160 ⟨a70159, a70158, a70155, trivial, trivial, trivial, trivial, a70146, trivial⟩

theorem a70161 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1754.g70161 ⟨a70160, a70140, a70132, trivial, trivial, a70119, trivial⟩

theorem a70162 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1754.g70162 ⟨a70161, a70104, a70084, trivial⟩

theorem a70163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1754.g70163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70164 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1754.g70164 ⟨a70163, trivial, trivial⟩

theorem a70165 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1754.g70165 ⟨trivial, a70164, trivial⟩

theorem a70166 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1754.g70166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70167 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1754.g70167 ⟨a70166, trivial, a70165, trivial⟩

theorem a70168 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1754.g70168 ⟨trivial, a70167, trivial⟩

theorem a70169 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1754.g70169 ⟨a70168, a70162, trivial⟩

theorem a70170 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1754.g70170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70171 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1754.g70171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70172 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1754.g70172 ⟨trivial, trivial, a70171, trivial, trivial⟩

theorem a70173 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1754.g70173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70174 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1754.g70174 ⟨a70173, a70172, a70170, trivial, trivial⟩

theorem a70175 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1754.g70175 ⟨a70174, trivial, trivial⟩

theorem a70176 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1754.g70176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70177 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1754.g70177 ⟨a70176, a70175, trivial⟩

theorem a70178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1754.g70178 ⟨trivial, trivial, trivial⟩

theorem a70179 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1754.g70179 ⟨trivial, trivial, trivial⟩

theorem a70180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1754.g70180 ⟨trivial, a70179, trivial⟩

theorem a70181 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1754.g70181 ⟨trivial, a70180, trivial, a70178, trivial⟩

theorem a70182 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1754.g70182 ⟨trivial, trivial, trivial, trivial⟩

theorem a70183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1754.g70183 ⟨trivial, a70182, trivial, trivial, trivial, trivial, trivial⟩

theorem a70184 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1754.g70184 ⟨a70183, trivial, trivial⟩

theorem a70185 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1754.g70185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70186 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1754.g70186 ⟨a70185, a70184, trivial⟩

theorem a70187 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1754.g70187 ⟨trivial, a70186, trivial⟩

theorem a70188 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1754.g70188 ⟨trivial, trivial, trivial, trivial⟩

theorem a70189 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1754.g70189 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70190 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 246 Block1754.g70190 ⟨trivial, trivial, trivial, trivial, a70189, trivial, trivial, a70188, trivial⟩

theorem a70191 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1754.g70191 ⟨a70190, a70187, a70181, a70177, trivial⟩

theorem a70192 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1754.g70192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70193 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1754.g70193 ⟨trivial, trivial, trivial⟩

theorem a70194 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1754.g70194 ⟨trivial, trivial, a70193, trivial⟩

theorem a70195 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1754.g70195 ⟨trivial, trivial, a70194, trivial⟩

theorem a70196 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1754.g70196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70197 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1754.g70197 ⟨trivial, trivial, trivial, trivial⟩

theorem a70198 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1754.g70198 ⟨trivial, a70197, trivial⟩

theorem a70199 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1754.g70199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block1755.g70200 ⟨a70199, a70198, a70196, trivial, trivial, trivial⟩

theorem a70201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1755.g70201 ⟨a70200, trivial, trivial⟩

theorem a70202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1755.g70202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1755.g70203 ⟨a70202, trivial, trivial⟩

theorem a70204 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70204 ⟨trivial, a70203, trivial⟩

theorem a70205 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70205 ⟨trivial, trivial, trivial, trivial⟩

theorem a70206 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70206 ⟨trivial, a70205, trivial⟩

theorem a70207 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1755.g70207 ⟨trivial, a70206, trivial, trivial, trivial, trivial, trivial⟩

theorem a70208 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1755.g70208 ⟨a70207, a70204, a70201, trivial⟩

theorem a70209 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70209 ⟨trivial, trivial, trivial, trivial⟩

theorem a70210 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70210 ⟨trivial, trivial, trivial, trivial⟩

theorem a70211 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1755.g70211 ⟨trivial, trivial, a70210, trivial⟩

theorem a70212 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1755.g70212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 47 Block1755.g70213 ⟨a70212, trivial, a70211, trivial, trivial, trivial, trivial, trivial⟩

theorem a70214 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1755.g70214 ⟨a70213, trivial, trivial⟩

theorem a70215 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1755.g70215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1755.g70216 ⟨a70215, trivial, trivial⟩

theorem a70217 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70217 ⟨trivial, a70216, trivial⟩

theorem a70218 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1755.g70218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1755.g70219 ⟨a70218, a70217, a70214, trivial⟩

theorem a70220 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70220 ⟨trivial, a70219, trivial⟩

theorem a70221 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1755.g70221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70222 ⟨trivial, trivial, trivial, trivial⟩

theorem a70223 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70223 ⟨trivial, a70222, trivial⟩

theorem a70224 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1755.g70224 ⟨trivial, a70223, trivial, trivial⟩

theorem a70225 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70225 ⟨trivial, trivial, trivial, trivial⟩

theorem a70226 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70226 ⟨trivial, a70225, trivial⟩

theorem a70227 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1755.g70227 ⟨trivial, a70226, trivial, a70224, trivial⟩

theorem a70228 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70228 ⟨trivial, a70227, trivial⟩

theorem a70229 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1755.g70229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70230 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1755.g70230 ⟨a70229, a70228, trivial, trivial, trivial, trivial, a70221, trivial⟩

theorem a70231 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1755.g70231 ⟨a70230, a70220, a70209, a70208, trivial⟩

theorem a70232 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70232 ⟨trivial, a70231, trivial⟩

theorem a70233 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1755.g70233 ⟨trivial, trivial, trivial, trivial⟩

theorem a70234 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1755.g70234 ⟨trivial, trivial, trivial⟩

theorem a70235 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1755.g70235 ⟨trivial, a70234, trivial, trivial, a70233, trivial⟩

theorem a70236 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1755.g70236 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70237 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1755.g70237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70238 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1755.g70238 ⟨trivial, a70237, trivial⟩

theorem a70239 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1755.g70239 ⟨trivial, a70238, trivial, trivial, a70236, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
