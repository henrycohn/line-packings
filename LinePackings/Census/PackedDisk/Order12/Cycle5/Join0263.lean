module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1052
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1053
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1054
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1055
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0262

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42080 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42080 ⟨trivial, a42079, trivial⟩

theorem a42081 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1052.g42081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42082 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block1052.g42082 ⟨a42081, a42080, trivial, a42076, trivial, trivial, trivial, trivial, a42075, trivial⟩

theorem a42083 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1052.g42083 ⟨a42082, a42074, trivial, a42061, trivial, trivial, a42060, trivial⟩

theorem a42084 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1052.g42084 ⟨a42083, a42053, a42034, trivial⟩

theorem a42085 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1052.g42085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42086 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1052.g42086 ⟨a42085, trivial, trivial, trivial⟩

theorem a42087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1052.g42087 ⟨a42086, trivial, trivial⟩

theorem a42088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42088 ⟨trivial, a42087, trivial⟩

theorem a42089 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1052.g42089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42090 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1052.g42090 ⟨a42089, trivial, trivial, trivial, trivial⟩

theorem a42091 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1052.g42091 ⟨a42090, a42088, trivial⟩

theorem a42092 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1052.g42092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42093 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1052.g42093 ⟨a42092, a42091, trivial⟩

theorem a42094 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1052.g42094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1052.g42095 ⟨a42094, trivial, trivial, trivial⟩

theorem a42096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1052.g42096 ⟨a42095, trivial, trivial⟩

theorem a42097 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1052.g42097 ⟨trivial, trivial, trivial⟩

theorem a42098 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42098 ⟨trivial, a42097, trivial⟩

theorem a42099 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1052.g42099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1052.g42100 ⟨a42099, a42098, trivial, trivial, trivial, trivial⟩

theorem a42101 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1052.g42101 ⟨a42100, a42096, trivial⟩

theorem a42102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1052.g42102 ⟨trivial, trivial, trivial, trivial⟩

theorem a42103 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1052.g42103 ⟨trivial, trivial, trivial, trivial⟩

theorem a42104 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42104 ⟨trivial, a42103, trivial⟩

theorem a42105 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1052.g42105 ⟨trivial, a42104, trivial, trivial, a42102, trivial⟩

theorem a42106 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1052.g42106 ⟨a42105, a42101, trivial⟩

theorem a42107 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42107 ⟨trivial, a42106, trivial⟩

theorem a42108 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1052.g42108 ⟨trivial, trivial, trivial, trivial⟩

theorem a42109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1052.g42109 ⟨trivial, trivial, trivial⟩

theorem a42110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42110 ⟨trivial, a42109, trivial⟩

theorem a42111 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1052.g42111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42112 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1052.g42112 ⟨a42111, a42110, trivial, trivial⟩

theorem a42113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1052.g42113 ⟨trivial, trivial, trivial, trivial⟩

theorem a42114 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42114 ⟨trivial, a42113, trivial⟩

theorem a42115 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1052.g42115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42116 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1052.g42116 ⟨a42115, a42114, a42112, trivial⟩

theorem a42117 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42117 ⟨trivial, a42116, trivial⟩

theorem a42118 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1052.g42118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42119 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1052.g42119 ⟨trivial, a42118, trivial⟩

theorem a42120 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1053.g42120 ⟨trivial, a42119, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42121 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1053.g42121 ⟨a42120, a42117, trivial, trivial, trivial, a42108, trivial⟩

theorem a42122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1053.g42122 ⟨a42121, a42107, trivial, trivial, a42093, trivial⟩

theorem a42123 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1053.g42123 ⟨a42122, trivial, trivial⟩

theorem a42124 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1053.g42124 ⟨trivial, trivial, trivial⟩

theorem a42125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1053.g42125 ⟨trivial, trivial, a42124, trivial⟩

theorem a42126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1053.g42126 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42127 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1053.g42127 ⟨a42126, trivial, trivial⟩

theorem a42128 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1053.g42128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42129 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1053.g42129 ⟨a42128, a42127, trivial⟩

theorem a42130 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42130 ⟨trivial, a42129, trivial⟩

theorem a42131 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1053.g42131 ⟨trivial, trivial, trivial, trivial⟩

theorem a42132 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42132 ⟨trivial, a42131, trivial⟩

theorem a42133 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1053.g42133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42134 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1053.g42134 ⟨a42133, a42132, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1053.g42135 ⟨a42134, a42130, trivial, trivial, a42125, trivial⟩

theorem a42136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1053.g42136 ⟨a42135, trivial, trivial⟩

theorem a42137 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42137 ⟨trivial, a42136, trivial⟩

theorem a42138 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1053.g42138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1053.g42139 ⟨a42138, trivial, trivial, trivial, trivial⟩

theorem a42140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1053.g42140 ⟨a42139, trivial, trivial⟩

theorem a42141 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1053.g42141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1053.g42142 ⟨a42141, a42140, trivial⟩

theorem a42143 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42143 ⟨trivial, a42142, trivial⟩

theorem a42144 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1053.g42144 ⟨trivial, trivial, trivial, trivial⟩

theorem a42145 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42145 ⟨trivial, a42144, trivial⟩

theorem a42146 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1053.g42146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42147 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1053.g42147 ⟨a42146, a42145, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1053.g42148 ⟨a42147, a42143, trivial, trivial⟩

theorem a42149 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1053.g42149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1053.g42150 ⟨a42149, trivial, trivial, trivial, trivial, trivial⟩

theorem a42151 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1053.g42151 ⟨a42150, trivial, trivial⟩

theorem a42152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1053.g42152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1053.g42153 ⟨a42152, a42151, trivial⟩

theorem a42154 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42154 ⟨trivial, a42153, trivial⟩

theorem a42155 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1053.g42155 ⟨trivial, trivial, trivial, trivial⟩

theorem a42156 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1053.g42156 ⟨trivial, trivial, a42155, trivial⟩

theorem a42157 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1053.g42157 ⟨trivial, a42156, trivial⟩

theorem a42158 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1053.g42158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42159 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1053.g42159 ⟨a42158, a42157, trivial, trivial, trivial, trivial, trivial⟩

theorem a42160 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1054.g42160 ⟨a42159, a42154, trivial, trivial⟩

theorem a42161 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42161 ⟨trivial, a42160, trivial⟩

theorem a42162 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1054.g42162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1054.g42163 ⟨trivial, trivial, trivial, trivial⟩

theorem a42164 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42164 ⟨trivial, a42163, trivial⟩

theorem a42165 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1054.g42165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42166 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1054.g42166 ⟨a42165, a42164, trivial, trivial, trivial⟩

theorem a42167 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42167 ⟨trivial, a42166, trivial⟩

theorem a42168 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1054.g42168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42169 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42169 ⟨trivial, a42168, trivial⟩

theorem a42170 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1054.g42170 ⟨trivial, a42169, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42171 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1054.g42171 ⟨a42170, a42167, trivial, trivial, trivial, trivial, trivial, a42162, trivial⟩

theorem a42172 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1054.g42172 ⟨a42171, a42161, trivial, trivial, trivial, a42148, trivial⟩

theorem a42173 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1054.g42173 ⟨a42172, a42137, a42123, trivial⟩

theorem a42174 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1054.g42174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42175 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1054.g42175 ⟨a42174, trivial, trivial, trivial⟩

theorem a42176 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42176 ⟨trivial, a42175, trivial⟩

theorem a42177 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1054.g42177 ⟨a42176, a42173, trivial⟩

theorem a42178 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1054.g42178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42179 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1054.g42179 ⟨a42178, trivial, trivial, trivial, trivial⟩

theorem a42180 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1054.g42180 ⟨a42179, trivial⟩

theorem a42181 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42181 ⟨trivial, a42180, trivial⟩

theorem a42182 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1054.g42182 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1054.g42183 ⟨a42182, a42181, trivial, trivial, trivial⟩

theorem a42184 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1054.g42184 ⟨a42183, trivial, trivial⟩

theorem a42185 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1054.g42185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42186 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1054.g42186 ⟨a42185, trivial⟩

theorem a42187 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42187 ⟨trivial, a42186, trivial⟩

theorem a42188 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1054.g42188 ⟨trivial, a42187, trivial, trivial, trivial, trivial, trivial⟩

theorem a42189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1054.g42189 ⟨a42188, trivial, trivial, trivial⟩

theorem a42190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1054.g42190 ⟨a42189, a42184, trivial⟩

theorem a42191 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1054.g42191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42192 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1054.g42192 ⟨a42191, a42190, trivial⟩

theorem a42193 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1054.g42193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42194 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1054.g42194 ⟨a42193, trivial, trivial, trivial, trivial, trivial⟩

theorem a42195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1054.g42195 ⟨a42194, a42192, trivial⟩

theorem a42196 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1054.g42196 ⟨trivial, a42195, trivial⟩

theorem a42197 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1054.g42197 ⟨trivial, trivial, trivial⟩

theorem a42198 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1054.g42198 ⟨trivial, trivial, trivial⟩

theorem a42199 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1054.g42199 ⟨trivial, trivial, trivial⟩

theorem a42200 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1055.g42200 ⟨trivial, a42199, a42198, trivial⟩

theorem a42201 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42201 ⟨trivial, a42200, trivial⟩

theorem a42202 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1055.g42202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42203 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1055.g42203 ⟨a42202, a42201, trivial, trivial, trivial, a42197, trivial⟩

theorem a42204 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1055.g42204 ⟨a42203, a42196, trivial, trivial⟩

theorem a42205 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1055.g42205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1055.g42206 ⟨a42205, trivial, trivial, trivial⟩

theorem a42207 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1055.g42207 ⟨a42206, trivial, trivial⟩

theorem a42208 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42208 ⟨trivial, a42207, trivial⟩

theorem a42209 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1055.g42209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1055.g42210 ⟨a42209, a42208, trivial⟩

theorem a42211 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42211 ⟨trivial, a42210, trivial⟩

theorem a42212 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1055.g42212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42213 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1055.g42213 ⟨a42212, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42214 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1055.g42214 ⟨a42213, a42211, trivial, trivial⟩

theorem a42215 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42215 ⟨trivial, a42214, trivial⟩

theorem a42216 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1055.g42216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42217 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1055.g42217 ⟨trivial, trivial, trivial, trivial⟩

theorem a42218 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42218 ⟨trivial, a42217, trivial⟩

theorem a42219 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1055.g42219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42220 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1055.g42220 ⟨a42219, a42218, trivial, trivial, trivial⟩

theorem a42221 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42221 ⟨trivial, a42220, trivial⟩

theorem a42222 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1055.g42222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42223 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1055.g42223 ⟨a42222, a42221, trivial, trivial, trivial, trivial, trivial, a42216, trivial⟩

theorem a42224 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1055.g42224 ⟨a42223, a42215, trivial, a42204, trivial⟩

theorem a42225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1055.g42225 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1055.g42226 ⟨a42225, trivial, trivial⟩

theorem a42227 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1055.g42227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42228 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1055.g42228 ⟨a42227, a42226, trivial⟩

theorem a42229 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42229 ⟨trivial, a42228, trivial⟩

theorem a42230 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1055.g42230 ⟨trivial, a42229, trivial, trivial⟩

theorem a42231 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1055.g42231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42232 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1055.g42232 ⟨a42231, trivial⟩

theorem a42233 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42233 ⟨trivial, a42232, trivial⟩

theorem a42234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1055.g42234 ⟨trivial, a42233, trivial, trivial, trivial⟩

theorem a42235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1055.g42235 ⟨a42234, trivial, trivial⟩

theorem a42236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42236 ⟨trivial, a42235, trivial⟩

theorem a42237 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1055.g42237 ⟨trivial, trivial, trivial, trivial⟩

theorem a42238 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42238 ⟨trivial, a42237, trivial⟩

theorem a42239 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1055.g42239 ⟨trivial, a42238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
