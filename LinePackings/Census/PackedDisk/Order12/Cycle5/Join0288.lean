module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1152
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1153
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1154
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1155
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0285
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0286
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0287

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1152.g46080 ⟨a46079, a46078, a46071, trivial⟩

theorem a46081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1152.g46081 ⟨trivial, trivial, trivial⟩

theorem a46082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46082 ⟨trivial, a46081, trivial⟩

theorem a46083 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46083 ⟨trivial, a46082, trivial⟩

theorem a46084 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1152.g46084 ⟨trivial, a46083, trivial, trivial⟩

theorem a46085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1152.g46085 ⟨trivial, trivial, trivial, trivial⟩

theorem a46086 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46086 ⟨trivial, a46085, trivial⟩

theorem a46087 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1152.g46087 ⟨trivial, a46086, a46084, trivial⟩

theorem a46088 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46088 ⟨trivial, a46087, trivial⟩

theorem a46089 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1152.g46089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46090 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46090 ⟨trivial, a46089, trivial⟩

theorem a46091 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1152.g46091 ⟨trivial, a46090, trivial, trivial, trivial, trivial, trivial⟩

theorem a46092 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1152.g46092 ⟨a46091, a46088, a46080, trivial⟩

theorem a46093 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46093 ⟨trivial, a46092, trivial⟩

theorem a46094 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1152.g46094 ⟨trivial, trivial, trivial, trivial⟩

theorem a46095 : GoodAt (mkPar 12 5) tab12 [2, 2, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1152.g46095 ⟨a46094, trivial⟩

theorem a46096 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1152.g46096 ⟨trivial, a46095, trivial, trivial, trivial⟩

theorem a46097 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1152.g46097 ⟨a46096, a46093, trivial, trivial⟩

theorem a46098 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1152.g46098 ⟨trivial, trivial, trivial⟩

theorem a46099 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46099 ⟨trivial, a46098, trivial⟩

theorem a46100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1152.g46100 ⟨trivial, a46099, trivial, trivial, trivial⟩

theorem a46101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1152.g46101 ⟨a46100, trivial, trivial⟩

theorem a46102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1152.g46102 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1152.g46103 ⟨a46102, trivial, trivial⟩

theorem a46104 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46104 ⟨trivial, a46103, trivial⟩

theorem a46105 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1152.g46105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46106 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1152.g46106 ⟨a46105, a46104, a46101, trivial⟩

theorem a46107 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1152.g46107 ⟨trivial, trivial, trivial, trivial⟩

theorem a46108 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1152.g46108 ⟨trivial, trivial, a46107, trivial, trivial, trivial, trivial⟩

theorem a46109 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1152.g46109 ⟨a46108, trivial, trivial⟩

theorem a46110 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1152.g46110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46111 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1152.g46111 ⟨a46110, trivial, a46109, trivial⟩

theorem a46112 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46112 ⟨trivial, a46111, trivial⟩

theorem a46113 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1152.g46113 ⟨trivial, trivial, trivial, trivial⟩

theorem a46114 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1152.g46114 ⟨trivial, trivial, trivial, a46113, trivial⟩

theorem a46115 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46115 ⟨trivial, a46114, trivial⟩

theorem a46116 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1152.g46116 ⟨trivial, a46115, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46117 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1152.g46117 ⟨a46116, a46112, trivial, a46106, trivial⟩

theorem a46118 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1152.g46118 ⟨trivial, a46117, trivial⟩

theorem a46119 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1152.g46119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46120 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1153.g46120 ⟨trivial, trivial, trivial, trivial⟩

theorem a46121 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1153.g46121 ⟨trivial, trivial, trivial, trivial, a46120, trivial⟩

theorem a46122 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46122 ⟨trivial, a46121, trivial⟩

theorem a46123 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1153.g46123 ⟨trivial, a46122, trivial, trivial, trivial, a46119, trivial⟩

theorem a46124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1153.g46124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46125 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46125 ⟨trivial, a46124, trivial⟩

theorem a46126 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1153.g46126 ⟨trivial, a46125, trivial, trivial, trivial⟩

theorem a46127 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1153.g46127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46128 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1153.g46128 ⟨trivial, trivial, trivial, trivial⟩

theorem a46129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 12 Block1153.g46129 ⟨trivial, trivial, a46128, a46127, trivial⟩

theorem a46130 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46130 ⟨trivial, a46129, trivial⟩

theorem a46131 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1153.g46131 ⟨trivial, a46130, trivial, a46126, trivial⟩

theorem a46132 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46132 ⟨a46131, trivial⟩

theorem a46133 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1153.g46133 ⟨trivial, a46132, trivial, trivial⟩

theorem a46134 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1153.g46134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1153.g46135 ⟨trivial, trivial, trivial, trivial⟩

theorem a46136 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1153.g46136 ⟨trivial, a46135, trivial, trivial⟩

theorem a46137 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1153.g46137 ⟨trivial, trivial, trivial, a46136, trivial⟩

theorem a46138 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46138 ⟨trivial, a46137, trivial⟩

theorem a46139 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1153.g46139 ⟨trivial, a46138, trivial, trivial, a46134, trivial⟩

theorem a46140 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46140 ⟨trivial, a46139, trivial⟩

theorem a46141 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1153.g46141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46142 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46142 ⟨a46141, trivial⟩

theorem a46143 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1153.g46143 ⟨a46142, trivial, trivial, trivial, trivial, trivial⟩

theorem a46144 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46144 ⟨a46143, trivial⟩

theorem a46145 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 127 Block1153.g46145 ⟨a46144, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46146 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block1153.g46146 ⟨a46145, a46140, trivial, a46133, trivial, trivial, trivial, trivial, a46123, trivial⟩

theorem a46147 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block1153.g46147 ⟨a46146, a46118, trivial, a46097, a46069, trivial, trivial, trivial, a46062, trivial⟩

theorem a46148 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1153.g46148 ⟨a46147, a46050, trivial, a45992, trivial, trivial, trivial, a45969, trivial⟩

theorem a46149 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1153.g46149 ⟨a46148, a45910, trivial, trivial, a45823, trivial⟩

theorem a46150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1153.g46150 ⟨a46149, a45689, trivial⟩

theorem a46151 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1153.g46151 ⟨trivial, trivial, trivial, trivial⟩

theorem a46152 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46152 ⟨trivial, a46151, trivial⟩

theorem a46153 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1153.g46153 ⟨trivial, a46152, trivial, trivial, trivial⟩

theorem a46154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1153.g46154 ⟨trivial, a46153, trivial⟩

theorem a46155 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46155 ⟨a46154, trivial⟩

theorem a46156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1153.g46156 ⟨a46155, trivial, trivial⟩

theorem a46157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46157 ⟨a46156, trivial⟩

theorem a46158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1153.g46158 ⟨a46157, trivial⟩

theorem a46159 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1153.g46159 ⟨trivial, trivial, trivial, trivial⟩

theorem a46160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1154.g46160 ⟨a46159, trivial, trivial⟩

theorem a46161 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46161 ⟨a46160, a46158, trivial⟩

theorem a46162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1154.g46162 ⟨trivial, trivial, trivial⟩

theorem a46163 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1154.g46163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46164 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1154.g46164 ⟨a46163, trivial, trivial, trivial, trivial, trivial⟩

theorem a46165 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1154.g46165 ⟨a46164, trivial, trivial, a46162, trivial⟩

theorem a46166 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46166 ⟨a46165, a46161, trivial⟩

theorem a46167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1154.g46167 ⟨trivial, trivial, trivial⟩

theorem a46168 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1154.g46168 ⟨trivial, trivial, trivial⟩

theorem a46169 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1154.g46169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1154.g46170 ⟨a46169, a46168, a46167, trivial⟩

theorem a46171 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1154.g46171 ⟨trivial, trivial, trivial⟩

theorem a46172 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1154.g46172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46173 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46173 ⟨a46172, a46171, trivial⟩

theorem a46174 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1154.g46174 ⟨a46173, trivial⟩

theorem a46175 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1154.g46175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46176 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1154.g46176 ⟨trivial, trivial, trivial, trivial⟩

theorem a46177 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1154.g46177 ⟨trivial, trivial, trivial, trivial⟩

theorem a46178 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1154.g46178 ⟨a46177, trivial⟩

theorem a46179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1154.g46179 ⟨trivial, trivial, trivial, trivial⟩

theorem a46180 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1154.g46180 ⟨a46179, trivial⟩

theorem a46181 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46181 ⟨trivial, a46180, trivial⟩

theorem a46182 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1154.g46182 ⟨trivial, trivial, a46181, trivial⟩

theorem a46183 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 479 Block1154.g46183 ⟨trivial, trivial, trivial, a46182, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46184 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1154.g46184 ⟨a46183, a46178, trivial, a46176, trivial, trivial, trivial, a46175, trivial⟩

theorem a46185 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1154.g46185 ⟨a46184, a46174, trivial, trivial, a46170, trivial⟩

theorem a46186 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46186 ⟨a46185, a46166, trivial⟩

theorem a46187 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1154.g46187 ⟨trivial, trivial, trivial⟩

theorem a46188 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46188 ⟨trivial, a46187, trivial⟩

theorem a46189 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46189 ⟨a46188, a46186, trivial⟩

theorem a46190 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1154.g46190 ⟨a46189, a46150, trivial⟩

theorem a46191 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1154.g46191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46192 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1154.g46192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46193 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46193 ⟨trivial, a46192, trivial⟩

theorem a46194 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46194 ⟨trivial, a46193, trivial⟩

theorem a46195 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1154.g46195 ⟨trivial, a46194, trivial, a46191, trivial⟩

theorem a46196 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46196 ⟨trivial, a46195, trivial⟩

theorem a46197 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1154.g46197 ⟨trivial, a46196, trivial, trivial, trivial⟩

theorem a46198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1154.g46198 ⟨trivial, a46197, trivial⟩

theorem a46199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1154.g46199 ⟨a46198, trivial⟩

theorem a46200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1155.g46200 ⟨a46199, trivial, trivial⟩

theorem a46201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1155.g46201 ⟨a46200, trivial⟩

theorem a46202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1155.g46202 ⟨a46201, trivial⟩

theorem a46203 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1155.g46203 ⟨trivial, trivial, trivial⟩

theorem a46204 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1155.g46204 ⟨trivial, trivial, trivial⟩

theorem a46205 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46205 ⟨trivial, a46204, trivial⟩

theorem a46206 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46206 ⟨trivial, a46205, trivial⟩

theorem a46207 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1155.g46207 ⟨trivial, trivial, trivial, trivial⟩

theorem a46208 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1155.g46208 ⟨a46207, trivial⟩

theorem a46209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1155.g46209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46210 ⟨trivial, a46209, trivial⟩

theorem a46211 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1155.g46211 ⟨trivial, a46210, trivial, trivial⟩

theorem a46212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1155.g46212 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1155.g46213 ⟨trivial, trivial, a46212, trivial⟩

theorem a46214 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46214 ⟨trivial, a46213, trivial⟩

theorem a46215 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1155.g46215 ⟨trivial, a46214, a46211, trivial⟩

theorem a46216 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1155.g46216 ⟨a46215, trivial⟩

theorem a46217 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 87 Block1155.g46217 ⟨trivial, a46216, trivial, a46208, trivial, trivial, trivial, trivial⟩

theorem a46218 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1155.g46218 ⟨a46217, a46206, trivial, a46203, trivial⟩

theorem a46219 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1155.g46219 ⟨a46218, trivial, trivial⟩

theorem a46220 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1155.g46220 ⟨a46219, a46202, trivial⟩

theorem a46221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1155.g46221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1155.g46222 ⟨trivial, trivial, trivial, a46221, trivial⟩

theorem a46223 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1155.g46223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46224 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46224 ⟨trivial, a46223, trivial⟩

theorem a46225 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1155.g46225 ⟨trivial, a46224, trivial, trivial, trivial, trivial, a46222, trivial⟩

theorem a46226 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1155.g46226 ⟨trivial, trivial, a46225, trivial⟩

theorem a46227 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1155.g46227 ⟨a46226, trivial⟩

theorem a46228 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1155.g46228 ⟨trivial, a46227, trivial, trivial, trivial, trivial⟩

theorem a46229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1155.g46229 ⟨a46228, trivial, trivial, trivial⟩

theorem a46230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1155.g46230 ⟨a46229, trivial, trivial⟩

theorem a46231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46231 ⟨trivial, a46230, trivial⟩

theorem a46232 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1155.g46232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46233 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1155.g46233 ⟨a46232, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1155.g46234 ⟨a46233, trivial, trivial, trivial, trivial⟩

theorem a46235 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1155.g46235 ⟨a46234, a46231, trivial⟩

theorem a46236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1155.g46236 ⟨trivial, trivial, trivial, trivial⟩

theorem a46237 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1155.g46237 ⟨trivial, trivial, trivial⟩

theorem a46238 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1155.g46238 ⟨trivial, a46237, trivial⟩

theorem a46239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1155.g46239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
