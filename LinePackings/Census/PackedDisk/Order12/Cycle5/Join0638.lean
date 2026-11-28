module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2552
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2553
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2554
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2555
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0637

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102080 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2552.g102080 ⟨trivial, trivial, a102079, trivial⟩

theorem a102081 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2552.g102081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102082 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2552.g102082 ⟨a102081, trivial, trivial⟩

theorem a102083 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102083 ⟨trivial, a102082, trivial⟩

theorem a102084 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102085 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2552.g102085 ⟨a102084, a102083, a102080, trivial, trivial⟩

theorem a102086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2552.g102086 ⟨trivial, trivial, trivial, trivial⟩

theorem a102087 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102087 ⟨trivial, a102086, trivial⟩

theorem a102088 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2552.g102088 ⟨trivial, trivial, trivial⟩

theorem a102089 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102089 ⟨trivial, a102088, trivial⟩

theorem a102090 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2552.g102090 ⟨trivial, a102089, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102091 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2552.g102091 ⟨a102090, a102087, trivial⟩

theorem a102092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102093 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2552.g102093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2552.g102094 ⟨a102093, trivial, a102092, trivial⟩

theorem a102095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102096 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102097 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102097 ⟨trivial, a102096, trivial⟩

theorem a102098 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2552.g102098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102099 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2552.g102099 ⟨a102098, a102097, trivial, trivial, trivial, trivial, a102095, trivial⟩

theorem a102100 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2552.g102100 ⟨a102099, a102094, trivial⟩

theorem a102101 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102101 ⟨trivial, a102100, trivial⟩

theorem a102102 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2552.g102102 ⟨trivial, a102101, a102091, trivial⟩

theorem a102103 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2552.g102103 ⟨trivial, trivial, trivial⟩

theorem a102104 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102105 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102106 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2552.g102106 ⟨a102105, trivial⟩

theorem a102107 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2552.g102107 ⟨trivial, trivial, trivial, trivial⟩

theorem a102108 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2552.g102108 ⟨a102107, trivial⟩

theorem a102109 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2552.g102109 ⟨trivial, a102108, a102106, trivial, trivial⟩

theorem a102110 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2552.g102110 ⟨trivial, trivial, trivial, trivial⟩

theorem a102111 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102112 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2552.g102112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102113 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102113 ⟨trivial, a102112, trivial⟩

theorem a102114 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2552.g102114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102115 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2552.g102115 ⟨a102114, a102113, a102111, trivial⟩

theorem a102116 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2552.g102116 ⟨a102115, trivial⟩

theorem a102117 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2552.g102117 ⟨trivial, a102116, a102110, trivial⟩

theorem a102118 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2552.g102118 ⟨trivial, trivial, trivial⟩

theorem a102119 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2552.g102119 ⟨trivial, a102118, trivial⟩

theorem a102120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 66 Block2553.g102120 ⟨trivial, a102119, a102117, a102109, a102104, trivial, a102103, trivial⟩

theorem a102121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2553.g102121 ⟨a102120, a102102, a102085, trivial, trivial⟩

theorem a102122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2553.g102122 ⟨a102121, trivial, trivial⟩

theorem a102123 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2553.g102123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102124 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2553.g102124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102125 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2553.g102125 ⟨trivial, trivial, trivial⟩

theorem a102126 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102126 ⟨trivial, a102125, trivial⟩

theorem a102127 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 71 Block2553.g102127 ⟨trivial, a102126, a102124, a102123, trivial, trivial, trivial, trivial⟩

theorem a102128 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2553.g102128 ⟨a102127, trivial, trivial⟩

theorem a102129 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2553.g102129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102130 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2553.g102130 ⟨a102129, trivial, trivial⟩

theorem a102131 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102131 ⟨trivial, a102130, trivial⟩

theorem a102132 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2553.g102132 ⟨trivial, a102131, trivial, trivial⟩

theorem a102133 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2553.g102133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2553.g102134 ⟨a102133, trivial, trivial, trivial⟩

theorem a102135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2553.g102135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102136 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2553.g102136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a102135, trivial⟩

theorem a102137 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2553.g102137 ⟨a102136, a102134, trivial⟩

theorem a102138 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102138 ⟨trivial, a102137, trivial⟩

theorem a102139 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2553.g102139 ⟨trivial, trivial, trivial, trivial⟩

theorem a102140 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102140 ⟨trivial, a102139, trivial⟩

theorem a102141 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2553.g102141 ⟨trivial, a102140, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102142 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2553.g102142 ⟨a102141, a102138, trivial, trivial⟩

theorem a102143 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102143 ⟨trivial, a102142, trivial⟩

theorem a102144 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2553.g102144 ⟨trivial, a102143, a102132, trivial⟩

theorem a102145 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2553.g102145 ⟨trivial, trivial, trivial⟩

theorem a102146 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102146 ⟨trivial, a102145, trivial⟩

theorem a102147 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2553.g102147 ⟨trivial, a102146, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102148 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2553.g102148 ⟨a102147, trivial, trivial⟩

theorem a102149 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102149 ⟨trivial, a102148, trivial⟩

theorem a102150 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2553.g102150 ⟨trivial, trivial, trivial, trivial⟩

theorem a102151 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2553.g102151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2553.g102152 ⟨trivial, trivial, trivial, trivial⟩

theorem a102153 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102153 ⟨trivial, a102152, trivial⟩

theorem a102154 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2553.g102154 ⟨trivial, a102153, trivial, trivial, trivial⟩

theorem a102155 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102155 ⟨trivial, a102154, trivial⟩

theorem a102156 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2553.g102156 ⟨trivial, a102155, trivial, trivial⟩

theorem a102157 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2553.g102157 ⟨trivial, trivial, trivial, trivial⟩

theorem a102158 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2553.g102158 ⟨trivial, a102157, trivial⟩

theorem a102159 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2553.g102159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102160 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2554.g102160 ⟨a102159, a102158, a102156, a102151, trivial, trivial, a102150, trivial⟩

theorem a102161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2554.g102161 ⟨a102160, a102149, a102144, trivial, trivial, a102128, trivial⟩

theorem a102162 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2554.g102162 ⟨a102161, a102122, trivial⟩

theorem a102163 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2554.g102164 ⟨a102163, trivial, trivial⟩

theorem a102165 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2554.g102165 ⟨trivial, trivial, trivial⟩

theorem a102166 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2554.g102166 ⟨trivial, a102165, trivial, trivial⟩

theorem a102167 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102167 ⟨trivial, a102166, trivial⟩

theorem a102168 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102168 ⟨trivial, a102167, trivial⟩

theorem a102169 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102170 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2554.g102170 ⟨a102169, trivial, trivial⟩

theorem a102171 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2554.g102171 ⟨a102170, trivial⟩

theorem a102172 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2554.g102173 ⟨a102172, a102171, a102168, trivial, trivial, a102164, trivial⟩

theorem a102174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2554.g102174 ⟨a102173, trivial, trivial⟩

theorem a102175 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2554.g102175 ⟨trivial, trivial, trivial, trivial⟩

theorem a102176 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2554.g102176 ⟨trivial, trivial, trivial, trivial, a102175, trivial⟩

theorem a102177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2554.g102177 ⟨a102176, a102174, trivial⟩

theorem a102178 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2554.g102178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2554.g102179 ⟨a102178, trivial, trivial, trivial⟩

theorem a102180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2554.g102180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102181 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2554.g102181 ⟨trivial, trivial, trivial, trivial⟩

theorem a102182 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102182 ⟨trivial, a102181, trivial⟩

theorem a102183 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2554.g102183 ⟨trivial, a102182, trivial, trivial, trivial, trivial, a102180, trivial⟩

theorem a102184 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2554.g102184 ⟨a102183, a102179, trivial⟩

theorem a102185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2554.g102185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102186 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2554.g102187 ⟨a102186, trivial, trivial, trivial, trivial⟩

theorem a102188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102188 ⟨trivial, a102187, trivial⟩

theorem a102189 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102190 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2554.g102190 ⟨a102189, a102188, a102185, trivial⟩

theorem a102191 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102191 ⟨trivial, a102190, trivial⟩

theorem a102192 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102192 ⟨trivial, a102191, trivial⟩

theorem a102193 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2554.g102193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102194 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2554.g102194 ⟨a102193, trivial, trivial, trivial⟩

theorem a102195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2554.g102195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102196 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2554.g102196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102197 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2554.g102197 ⟨trivial, a102196, trivial⟩

theorem a102198 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2554.g102198 ⟨trivial, a102197, trivial, trivial, trivial, trivial, a102195, trivial⟩

theorem a102199 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2554.g102199 ⟨a102198, a102194, trivial⟩

theorem a102200 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102200 ⟨trivial, a102199, trivial⟩

theorem a102201 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2555.g102201 ⟨trivial, trivial, trivial, trivial⟩

theorem a102202 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2555.g102202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102203 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102203 ⟨trivial, a102202, trivial⟩

theorem a102204 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102204 ⟨trivial, a102203, trivial⟩

theorem a102205 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2555.g102205 ⟨trivial, trivial, trivial, trivial⟩

theorem a102206 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102206 ⟨trivial, a102205, trivial⟩

theorem a102207 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2555.g102207 ⟨trivial, a102206, a102204, trivial, trivial, trivial, a102201, trivial⟩

theorem a102208 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2555.g102208 ⟨a102207, a102200, a102192, trivial, trivial, a102184, trivial⟩

theorem a102209 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2555.g102209 ⟨a102208, trivial, trivial⟩

theorem a102210 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2555.g102210 ⟨trivial, trivial, trivial, trivial⟩

theorem a102211 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2555.g102211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102212 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2555.g102212 ⟨a102211, a102210, trivial⟩

theorem a102213 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102213 ⟨trivial, a102212, trivial⟩

theorem a102214 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2555.g102214 ⟨trivial, trivial, trivial, trivial⟩

theorem a102215 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102215 ⟨trivial, a102214, trivial⟩

theorem a102216 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2555.g102216 ⟨trivial, a102215, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2555.g102217 ⟨a102216, a102213, trivial, trivial⟩

theorem a102218 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2555.g102218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2555.g102219 ⟨a102218, trivial, trivial⟩

theorem a102220 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102220 ⟨trivial, a102219, trivial⟩

theorem a102221 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2555.g102221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102222 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2555.g102222 ⟨a102221, a102220, trivial, trivial⟩

theorem a102223 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102223 ⟨trivial, a102222, trivial⟩

theorem a102224 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2555.g102224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102225 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2555.g102225 ⟨trivial, trivial, trivial⟩

theorem a102226 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2555.g102226 ⟨trivial, trivial, a102225, trivial, trivial, trivial, a102224, trivial⟩

theorem a102227 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2555.g102227 ⟨a102226, a102223, trivial, trivial, a102217, trivial⟩

theorem a102228 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2555.g102228 ⟨a102227, a102209, trivial⟩

theorem a102229 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2555.g102229 ⟨trivial, trivial, trivial⟩

theorem a102230 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102230 ⟨trivial, a102229, trivial⟩

theorem a102231 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2555.g102231 ⟨a102230, a102228, trivial⟩

theorem a102232 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2555.g102232 ⟨trivial, trivial, trivial⟩

theorem a102233 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2555.g102233 ⟨trivial, trivial, trivial⟩

theorem a102234 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102234 ⟨trivial, a102233, trivial⟩

theorem a102235 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2555.g102235 ⟨trivial, a102234, a102232, trivial⟩

theorem a102236 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2555.g102236 ⟨a102235, a102231, a102177, trivial⟩

theorem a102237 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2555.g102237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2555.g102238 ⟨a102237, trivial, trivial, trivial⟩

theorem a102239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2555.g102239 ⟨trivial, a102238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
