module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1352
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1353
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1354
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1355
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0332
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0335
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0336
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0337

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54080 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54080 ⟨trivial, a54079, trivial⟩

theorem a54081 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1352.g54081 ⟨a54080, a54078, trivial⟩

theorem a54082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1352.g54082 ⟨trivial, trivial, trivial⟩

theorem a54083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54083 ⟨trivial, a54082, trivial⟩

theorem a54084 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1352.g54084 ⟨trivial, a54083, trivial, trivial, trivial⟩

theorem a54085 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1352.g54085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54086 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54086 ⟨trivial, a54085, trivial⟩

theorem a54087 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1352.g54087 ⟨trivial, a54086, trivial, trivial, trivial, a54084, trivial⟩

theorem a54088 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1352.g54088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54089 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1352.g54089 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54090 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1352.g54090 ⟨trivial, trivial, a54089, trivial⟩

theorem a54091 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1352.g54091 ⟨trivial, trivial, trivial, trivial⟩

theorem a54092 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1352.g54092 ⟨trivial, a54091, trivial, trivial⟩

theorem a54093 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54093 ⟨trivial, a54092, trivial⟩

theorem a54094 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1352.g54094 ⟨trivial, a54093, trivial, trivial, trivial, trivial⟩

theorem a54095 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1352.g54095 ⟨trivial, trivial, trivial, trivial⟩

theorem a54096 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1352.g54096 ⟨trivial, trivial, trivial, trivial⟩

theorem a54097 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54097 ⟨trivial, a54096, trivial⟩

theorem a54098 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1352.g54098 ⟨trivial, a54097, a54095, trivial, trivial, trivial⟩

theorem a54099 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54099 ⟨trivial, a54098, trivial⟩

theorem a54100 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1352.g54100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54101 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1352.g54101 ⟨a54100, a54099, trivial, trivial, trivial, a54094, trivial⟩

theorem a54102 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54102 ⟨trivial, a54101, trivial⟩

theorem a54103 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1352.g54103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54104 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1352.g54104 ⟨a54103, trivial⟩

theorem a54105 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 255 Block1352.g54105 ⟨a54104, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54106 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 110 Block1352.g54106 ⟨a54105, a54102, a54090, trivial, trivial, a54088, trivial, trivial, trivial, a54087, trivial⟩

theorem a54107 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 14 Block1352.g54107 ⟨a54106, a54081, a54040, a54034, a54031, trivial, trivial, trivial, a54030, trivial⟩

theorem a54108 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1352.g54108 ⟨a54107, a54000, a53776, a53746, trivial, trivial, a53737, trivial⟩

theorem a54109 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1352.g54109 ⟨a54108, a53615, a53176, a53144, trivial⟩

theorem a54110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1352.g54110 ⟨trivial, trivial, trivial, trivial⟩

theorem a54111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1352.g54111 ⟨a54110, trivial⟩

theorem a54112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1352.g54112 ⟨a54111, trivial⟩

theorem a54113 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1352.g54113 ⟨trivial, trivial, trivial⟩

theorem a54114 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54114 ⟨trivial, a54113, trivial⟩

theorem a54115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1352.g54115 ⟨trivial, a54114, trivial, trivial⟩

theorem a54116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1352.g54116 ⟨a54115, a54112, trivial⟩

theorem a54117 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1352.g54117 ⟨trivial, trivial, trivial⟩

theorem a54118 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1352.g54118 ⟨a54117, trivial⟩

theorem a54119 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1352.g54119 ⟨trivial, a54118, trivial⟩

theorem a54120 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1353.g54120 ⟨trivial, a54119, trivial, trivial⟩

theorem a54121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1353.g54121 ⟨a54120, trivial⟩

theorem a54122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54122 ⟨trivial, a54121, trivial⟩

theorem a54123 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1353.g54123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54124 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1353.g54124 ⟨a54123, a54122, trivial⟩

theorem a54125 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1353.g54125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1353.g54126 ⟨a54125, a54124, trivial⟩

theorem a54127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54127 ⟨trivial, a54126, trivial⟩

theorem a54128 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1353.g54128 ⟨trivial, trivial, trivial⟩

theorem a54129 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1353.g54129 ⟨trivial, trivial, trivial, trivial⟩

theorem a54130 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54130 ⟨trivial, a54129, trivial⟩

theorem a54131 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1353.g54131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54132 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1353.g54132 ⟨a54131, a54130, trivial, trivial, trivial, a54128, trivial⟩

theorem a54133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1353.g54133 ⟨a54132, a54127, a54116, trivial⟩

theorem a54134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1353.g54134 ⟨trivial, trivial, trivial⟩

theorem a54135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1353.g54135 ⟨trivial, trivial, a54134, trivial⟩

theorem a54136 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1353.g54136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1353.g54137 ⟨a54136, trivial, trivial⟩

theorem a54138 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1353.g54138 ⟨a54137, trivial, trivial⟩

theorem a54139 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1353.g54139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1353.g54140 ⟨a54139, trivial, trivial, trivial, trivial, trivial⟩

theorem a54141 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1353.g54141 ⟨a54140, a54138, trivial⟩

theorem a54142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1353.g54142 ⟨trivial, trivial, trivial⟩

theorem a54143 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54143 ⟨trivial, a54142, trivial⟩

theorem a54144 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1353.g54144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54145 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1353.g54145 ⟨a54144, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1353.g54146 ⟨a54145, a54143, a54141, trivial⟩

theorem a54147 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54147 ⟨trivial, a54146, trivial⟩

theorem a54148 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1353.g54148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1353.g54149 ⟨trivial, trivial, trivial⟩

theorem a54150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54150 ⟨trivial, a54149, trivial⟩

theorem a54151 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1353.g54151 ⟨trivial, a54150, trivial, trivial⟩

theorem a54152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1353.g54152 ⟨trivial, trivial, trivial, trivial⟩

theorem a54153 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54153 ⟨trivial, a54152, trivial⟩

theorem a54154 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1353.g54154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54155 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1353.g54155 ⟨a54154, a54153, trivial, a54151, trivial⟩

theorem a54156 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54156 ⟨trivial, a54155, trivial⟩

theorem a54157 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1353.g54157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54158 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1353.g54158 ⟨trivial, a54157, trivial⟩

theorem a54159 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1353.g54159 ⟨trivial, a54158, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54160 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1354.g54160 ⟨a54159, a54156, trivial, trivial, trivial, trivial, a54148, trivial⟩

theorem a54161 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1354.g54161 ⟨a54160, a54147, a54135, a54133, trivial⟩

theorem a54162 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1354.g54162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54163 : GoodAt (mkPar 12 5) tab12 [1, 1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54163 ⟨trivial, a54162, trivial⟩

theorem a54164 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1354.g54164 ⟨a54163, a54161, trivial⟩

theorem a54165 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1354.g54165 ⟨a54164, a54109, trivial⟩

theorem a54166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1354.g54166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54167 ⟨trivial, a54166, trivial⟩

theorem a54168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1354.g54168 ⟨trivial, a54167, trivial, trivial⟩

theorem a54169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54169 ⟨trivial, a54168, trivial⟩

theorem a54170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1354.g54170 ⟨a54169, trivial⟩

theorem a54171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1354.g54171 ⟨trivial, a54170, trivial, trivial⟩

theorem a54172 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1354.g54172 ⟨a54171, trivial⟩

theorem a54173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1354.g54173 ⟨a54172, trivial⟩

theorem a54174 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1354.g54174 ⟨trivial, trivial, trivial⟩

theorem a54175 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1354.g54175 ⟨trivial, trivial, a54174, trivial⟩

theorem a54176 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1354.g54176 ⟨trivial, trivial, trivial, trivial⟩

theorem a54177 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1354.g54177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54178 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54178 ⟨trivial, a54177, trivial⟩

theorem a54179 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1354.g54179 ⟨trivial, a54178, a54176, trivial, trivial, trivial, trivial⟩

theorem a54180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1354.g54180 ⟨a54179, trivial, trivial⟩

theorem a54181 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54181 ⟨trivial, a54180, trivial⟩

theorem a54182 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1354.g54182 ⟨trivial, trivial, trivial⟩

theorem a54183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54183 ⟨trivial, a54182, trivial⟩

theorem a54184 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1354.g54184 ⟨trivial, a54183, trivial, trivial, trivial, trivial⟩

theorem a54185 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1354.g54185 ⟨a54184, a54181, trivial⟩

theorem a54186 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54186 ⟨trivial, a54185, trivial⟩

theorem a54187 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1354.g54187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54188 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1354.g54188 ⟨trivial, trivial, trivial, trivial⟩

theorem a54189 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54189 ⟨trivial, a54188, trivial⟩

theorem a54190 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1354.g54190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54191 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 11 Block1354.g54191 ⟨a54190, a54189, trivial, a54187, trivial, trivial, trivial⟩

theorem a54192 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1354.g54192 ⟨a54191, a54186, a54175, trivial, trivial⟩

theorem a54193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1354.g54193 ⟨a54192, a54173, trivial⟩

theorem a54194 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1354.g54194 ⟨trivial, trivial, trivial, trivial⟩

theorem a54195 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1354.g54195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1354.g54196 ⟨a54195, trivial, a54194, trivial⟩

theorem a54197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1354.g54197 ⟨a54196, trivial⟩

theorem a54198 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1354.g54198 ⟨trivial, a54197, trivial⟩

theorem a54199 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1354.g54199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1355.g54200 ⟨a54199, a54198, trivial, trivial⟩

theorem a54201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54201 ⟨a54200, trivial⟩

theorem a54202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1355.g54202 ⟨trivial, a54201, trivial⟩

theorem a54203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1355.g54203 ⟨trivial, a54202, trivial⟩

theorem a54204 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1355.g54204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1355.g54205 ⟨a54204, trivial, trivial, trivial, trivial, trivial⟩

theorem a54206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1355.g54206 ⟨a54205, a54203, trivial⟩

theorem a54207 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1355.g54207 ⟨trivial, trivial, trivial, trivial⟩

theorem a54208 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1355.g54208 ⟨a54207, trivial, a54206, trivial⟩

theorem a54209 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1355.g54209 ⟨trivial, trivial, trivial, trivial⟩

theorem a54210 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1355.g54210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54211 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1355.g54211 ⟨a54210, trivial, a54209, trivial⟩

theorem a54212 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54212 ⟨a54211, trivial⟩

theorem a54213 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1355.g54213 ⟨trivial, trivial, trivial, trivial⟩

theorem a54214 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1355.g54214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54215 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1355.g54215 ⟨a54214, trivial, a54213, trivial⟩

theorem a54216 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54216 ⟨a54215, trivial⟩

theorem a54217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1355.g54217 ⟨trivial, a54216, a54212, trivial⟩

theorem a54218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1355.g54218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1355.g54219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54220 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1355.g54220 ⟨trivial, a54219, trivial⟩

theorem a54221 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1355.g54221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1355.g54222 ⟨a54221, a54220, trivial, a54218, trivial⟩

theorem a54223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1355.g54223 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54224 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1355.g54224 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54225 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1355.g54225 ⟨trivial, a54224, trivial⟩

theorem a54226 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1355.g54226 ⟨trivial, a54225, trivial, trivial, trivial, trivial, a54223, trivial⟩

theorem a54227 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1355.g54227 ⟨a54226, trivial, a54222, trivial⟩

theorem a54228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54228 ⟨a54227, trivial⟩

theorem a54229 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1355.g54229 ⟨trivial, a54228, trivial⟩

theorem a54230 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1355.g54230 ⟨trivial, trivial, trivial, trivial⟩

theorem a54231 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54231 ⟨a54230, trivial⟩

theorem a54232 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1355.g54232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54233 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1355.g54233 ⟨trivial, trivial, a54232, trivial⟩

theorem a54234 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54234 ⟨a54233, trivial⟩

theorem a54235 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1355.g54235 ⟨trivial, a54234, a54231, trivial, trivial, trivial⟩

theorem a54236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1355.g54236 ⟨a54235, a54229, a54217, trivial, trivial⟩

theorem a54237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1355.g54237 ⟨a54236, trivial⟩

theorem a54238 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1355.g54238 ⟨trivial, trivial, trivial, trivial⟩

theorem a54239 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1355.g54239 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
