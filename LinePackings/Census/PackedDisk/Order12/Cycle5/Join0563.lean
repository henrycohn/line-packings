module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2252
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2253
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2254
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2255
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0561
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0562

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90080 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2252.g90080 ⟨trivial, trivial, trivial⟩

theorem a90081 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90081 ⟨trivial, a90080, trivial⟩

theorem a90082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2252.g90082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2252.g90083 ⟨a90082, trivial, trivial⟩

theorem a90084 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90084 ⟨trivial, a90083, trivial⟩

theorem a90085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90085 ⟨trivial, a90084, trivial⟩

theorem a90086 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90086 ⟨trivial, a90085, trivial⟩

theorem a90087 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2252.g90087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90088 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2252.g90088 ⟨a90087, a90086, a90081, trivial⟩

theorem a90089 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90089 ⟨trivial, a90088, trivial⟩

theorem a90090 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2252.g90090 ⟨trivial, a90089, trivial, a90079, trivial⟩

theorem a90091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2252.g90091 ⟨trivial, trivial, trivial, trivial⟩

theorem a90092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2252.g90092 ⟨trivial, a90091, trivial, trivial⟩

theorem a90093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2252.g90093 ⟨a90092, trivial⟩

theorem a90094 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90094 ⟨trivial, a90093, trivial⟩

theorem a90095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2252.g90095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90096 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2252.g90096 ⟨a90095, a90094, trivial⟩

theorem a90097 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2252.g90097 ⟨trivial, trivial, trivial, trivial⟩

theorem a90098 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2252.g90098 ⟨trivial, a90097, trivial, trivial, trivial⟩

theorem a90099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2252.g90099 ⟨a90098, trivial, trivial⟩

theorem a90100 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90100 ⟨trivial, a90099, trivial⟩

theorem a90101 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2252.g90101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2252.g90102 ⟨a90101, a90100, trivial⟩

theorem a90103 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90103 ⟨trivial, a90102, trivial⟩

theorem a90104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2252.g90104 ⟨trivial, trivial, trivial⟩

theorem a90105 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90105 ⟨trivial, a90104, trivial⟩

theorem a90106 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2252.g90106 ⟨trivial, trivial, a90105, trivial⟩

theorem a90107 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90107 ⟨trivial, a90106, trivial⟩

theorem a90108 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2252.g90108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90109 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block2252.g90109 ⟨a90108, a90107, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90110 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2252.g90110 ⟨a90109, a90103, a90096, trivial⟩

theorem a90111 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90111 ⟨trivial, a90110, trivial⟩

theorem a90112 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2252.g90112 ⟨trivial, trivial, trivial, trivial⟩

theorem a90113 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2252.g90113 ⟨trivial, trivial, trivial⟩

theorem a90114 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2252.g90114 ⟨trivial, trivial, a90113, trivial⟩

theorem a90115 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2252.g90115 ⟨trivial, a90114, trivial⟩

theorem a90116 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2252.g90116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90117 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2252.g90117 ⟨a90116, a90115, trivial, a90112, trivial⟩

theorem a90118 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2252.g90118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90119 : GoodAt (mkPar 12 5) tab12 [6, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2252.g90119 ⟨trivial, trivial, trivial, a90118, trivial, trivial⟩

theorem a90120 : GoodAt (mkPar 12 5) tab12 [0, 2, 7, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2253.g90120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90121 : GoodAt (mkPar 12 5) tab12 [2, 7, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90121 ⟨trivial, a90120, trivial⟩

theorem a90122 : GoodAt (mkPar 12 5) tab12 [7, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2253.g90122 ⟨trivial, a90121, trivial, trivial, trivial⟩

theorem a90123 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2253.g90123 ⟨trivial, trivial, trivial, trivial⟩

theorem a90124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90124 ⟨trivial, trivial, trivial⟩

theorem a90125 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90125 ⟨trivial, a90124, trivial⟩

theorem a90126 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2253.g90126 ⟨trivial, trivial, a90125, trivial⟩

theorem a90127 : GoodAt (mkPar 12 5) tab12 [2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90127 ⟨trivial, a90126, trivial⟩

theorem a90128 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2253.g90128 ⟨trivial, a90127, trivial, a90123, trivial⟩

theorem a90129 : GoodAt (mkPar 12 5) tab12 [9, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90129 ⟨trivial, a90128, trivial⟩

theorem a90130 : GoodAt (mkPar 12 5) tab12 [10, 8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2253.g90130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90131 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 11 318 Block2253.g90131 ⟨a90130, a90129, trivial, a90122, a90119, trivial, trivial, trivial, trivial, trivial, a90117, trivial⟩

theorem a90132 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 70 Block2253.g90132 ⟨a90131, a90111, trivial, a90090, a90076, a90068, trivial, trivial, a90067, trivial⟩

theorem a90133 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2253.g90133 ⟨a90132, a90044, a89963, a89917, a89894, trivial⟩

theorem a90134 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90134 ⟨trivial, trivial, trivial⟩

theorem a90135 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2253.g90135 ⟨trivial, a90134, trivial, trivial, trivial⟩

theorem a90136 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2253.g90136 ⟨trivial, trivial, trivial, a90135, trivial⟩

theorem a90137 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90137 ⟨trivial, trivial, trivial⟩

theorem a90138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90138 ⟨trivial, trivial, trivial⟩

theorem a90139 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90139 ⟨trivial, a90138, trivial⟩

theorem a90140 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2253.g90140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90141 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2253.g90141 ⟨a90140, a90139, a90137, trivial⟩

theorem a90142 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90142 ⟨trivial, trivial, trivial⟩

theorem a90143 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2253.g90143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2253.g90144 ⟨a90143, trivial, trivial⟩

theorem a90145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90145 ⟨trivial, a90144, trivial⟩

theorem a90146 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2253.g90146 ⟨trivial, trivial, trivial, trivial⟩

theorem a90147 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90147 ⟨trivial, a90146, trivial⟩

theorem a90148 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2253.g90148 ⟨trivial, a90147, trivial, trivial, trivial, trivial, trivial⟩

theorem a90149 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2253.g90149 ⟨a90148, a90145, a90142, trivial⟩

theorem a90150 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2253.g90150 ⟨trivial, trivial, a90149, trivial⟩

theorem a90151 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2253.g90151 ⟨trivial, trivial, trivial⟩

theorem a90152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2253.g90152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2253.g90153 ⟨a90152, trivial, trivial⟩

theorem a90154 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90154 ⟨trivial, a90153, trivial⟩

theorem a90155 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2253.g90155 ⟨trivial, trivial, trivial, trivial⟩

theorem a90156 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90156 ⟨trivial, a90155, trivial⟩

theorem a90157 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2253.g90157 ⟨trivial, a90156, trivial, trivial, trivial, trivial, trivial⟩

theorem a90158 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2253.g90158 ⟨a90157, a90154, a90151, trivial⟩

theorem a90159 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2253.g90159 ⟨trivial, a90158, trivial⟩

theorem a90160 : GoodAt (mkPar 12 5) tab12 [3, 4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2254.g90160 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90161 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2254.g90161 ⟨a90160, a90159, a90150, a90141, trivial⟩

theorem a90162 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2254.g90162 ⟨trivial, trivial, trivial, trivial⟩

theorem a90163 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90163 ⟨a90162, trivial⟩

theorem a90164 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90164 ⟨a90163, trivial⟩

theorem a90165 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2254.g90165 ⟨trivial, trivial, trivial, trivial⟩

theorem a90166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90166 ⟨a90165, a90164, trivial⟩

theorem a90167 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2254.g90167 ⟨trivial, trivial, trivial⟩

theorem a90168 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90168 ⟨a90167, trivial⟩

theorem a90169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90169 ⟨trivial, a90168, trivial⟩

theorem a90170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90170 ⟨trivial, a90169, trivial⟩

theorem a90171 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2254.g90171 ⟨trivial, trivial, trivial⟩

theorem a90172 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90172 ⟨a90171, trivial⟩

theorem a90173 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90173 ⟨a90172, trivial⟩

theorem a90174 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2254.g90174 ⟨trivial, a90173, trivial, trivial⟩

theorem a90175 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90175 ⟨a90174, a90170, trivial⟩

theorem a90176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2254.g90176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90177 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2254.g90177 ⟨a90176, trivial⟩

theorem a90178 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90178 ⟨trivial, a90177, trivial⟩

theorem a90179 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90179 ⟨trivial, a90178, trivial⟩

theorem a90180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2254.g90180 ⟨trivial, a90179, trivial, trivial⟩

theorem a90181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90181 ⟨a90180, a90175, trivial⟩

theorem a90182 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2254.g90182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2254.g90183 ⟨a90182, trivial, trivial, trivial, trivial⟩

theorem a90184 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90184 ⟨a90183, a90181, trivial⟩

theorem a90185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2254.g90185 ⟨trivial, trivial, trivial, trivial⟩

theorem a90186 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2254.g90186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90187 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2254.g90187 ⟨a90186, trivial, trivial, trivial, a90185, trivial⟩

theorem a90188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90188 ⟨a90187, a90184, trivial⟩

theorem a90189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90189 ⟨trivial, a90188, trivial⟩

theorem a90190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2254.g90190 ⟨trivial, trivial, trivial⟩

theorem a90191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90191 ⟨trivial, a90190, trivial⟩

theorem a90192 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90192 ⟨trivial, a90191, trivial⟩

theorem a90193 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2254.g90193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2254.g90194 ⟨a90193, a90192, trivial⟩

theorem a90195 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2254.g90195 ⟨trivial, trivial, trivial⟩

theorem a90196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2254.g90196 ⟨trivial, trivial, trivial⟩

theorem a90197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90197 ⟨trivial, a90196, trivial⟩

theorem a90198 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2254.g90198 ⟨trivial, a90197, trivial⟩

theorem a90199 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2254.g90199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90200 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2255.g90200 ⟨a90199, a90198, a90195, trivial⟩

theorem a90201 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90201 ⟨trivial, a90200, trivial⟩

theorem a90202 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2255.g90202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90203 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90203 ⟨trivial, a90202, trivial⟩

theorem a90204 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2255.g90204 ⟨trivial, a90203, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90205 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2255.g90205 ⟨a90204, a90201, trivial, trivial, trivial, a90194, trivial⟩

theorem a90206 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2255.g90206 ⟨a90205, a90189, a90166, trivial⟩

theorem a90207 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2255.g90207 ⟨trivial, trivial, trivial⟩

theorem a90208 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2255.g90208 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90209 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2255.g90209 ⟨a90208, a90207, trivial⟩

theorem a90210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2255.g90210 ⟨trivial, trivial, trivial, trivial⟩

theorem a90211 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2255.g90211 ⟨a90210, trivial, trivial⟩

theorem a90212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90212 ⟨trivial, a90211, trivial⟩

theorem a90213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90213 ⟨trivial, a90212, trivial⟩

theorem a90214 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90214 ⟨trivial, a90213, trivial⟩

theorem a90215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2255.g90215 ⟨trivial, trivial, trivial, trivial⟩

theorem a90216 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2255.g90216 ⟨trivial, trivial, trivial, trivial⟩

theorem a90217 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90217 ⟨trivial, a90216, trivial⟩

theorem a90218 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2255.g90218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90219 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2255.g90219 ⟨a90218, a90217, trivial, trivial, trivial, a90215, trivial⟩

theorem a90220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2255.g90220 ⟨a90219, a90214, a90209, trivial⟩

theorem a90221 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90221 ⟨trivial, a90220, trivial⟩

theorem a90222 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2255.g90222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2255.g90223 ⟨trivial, trivial, trivial⟩

theorem a90224 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90224 ⟨trivial, a90223, trivial⟩

theorem a90225 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2255.g90225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90226 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2255.g90226 ⟨a90225, a90224, a90222, trivial, trivial⟩

theorem a90227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2255.g90227 ⟨trivial, trivial, trivial⟩

theorem a90228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90228 ⟨trivial, a90227, trivial⟩

theorem a90229 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2255.g90229 ⟨trivial, a90228, trivial, trivial⟩

theorem a90230 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2255.g90230 ⟨trivial, trivial, trivial, trivial⟩

theorem a90231 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90231 ⟨trivial, a90230, trivial⟩

theorem a90232 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2255.g90232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90233 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90233 ⟨trivial, a90232, trivial⟩

theorem a90234 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2255.g90234 ⟨trivial, a90233, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90235 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2255.g90235 ⟨a90234, a90231, trivial, a90229, trivial⟩

theorem a90236 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90236 ⟨trivial, a90235, trivial⟩

theorem a90237 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2255.g90237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90238 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2255.g90238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90239 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2255.g90239 ⟨trivial, a90238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
