module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0952
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0953
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0954
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0955
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0236
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0237

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38080 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38080 ⟨trivial, a38079, trivial⟩

theorem a38081 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0952.g38081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38082 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0952.g38082 ⟨a38081, a38080, trivial, trivial, trivial, trivial⟩

theorem a38083 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38083 ⟨a38082, a38077, trivial⟩

theorem a38084 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0952.g38084 ⟨trivial, trivial, a38083, trivial⟩

theorem a38085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38085 ⟨trivial, trivial, trivial, trivial⟩

theorem a38086 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0952.g38086 ⟨trivial, trivial, a38085, trivial⟩

theorem a38087 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38087 ⟨trivial, trivial, trivial, trivial⟩

theorem a38088 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38088 ⟨trivial, a38087, trivial⟩

theorem a38089 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0952.g38089 ⟨trivial, a38088, trivial, trivial, trivial, trivial, trivial⟩

theorem a38090 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38090 ⟨a38089, a38086, trivial⟩

theorem a38091 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38091 ⟨trivial, a38090, trivial⟩

theorem a38092 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38092 ⟨trivial, trivial, trivial, trivial⟩

theorem a38093 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0952.g38093 ⟨a38092, trivial⟩

theorem a38094 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0952.g38094 ⟨trivial, a38093, trivial, trivial⟩

theorem a38095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38095 ⟨trivial, trivial, trivial, trivial⟩

theorem a38096 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38096 ⟨trivial, a38095, trivial⟩

theorem a38097 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0952.g38097 ⟨trivial, a38096, trivial, trivial⟩

theorem a38098 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38098 ⟨trivial, a38097, trivial⟩

theorem a38099 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0952.g38099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38100 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 23 Block0952.g38100 ⟨a38099, a38098, trivial, a38094, trivial, trivial, trivial, trivial⟩

theorem a38101 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0952.g38101 ⟨a38100, a38091, trivial, trivial⟩

theorem a38102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0952.g38102 ⟨a38101, trivial, trivial⟩

theorem a38103 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38103 ⟨trivial, trivial, trivial, trivial⟩

theorem a38104 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0952.g38104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38105 ⟨a38104, a38103, trivial⟩

theorem a38106 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38106 ⟨trivial, a38105, trivial⟩

theorem a38107 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0952.g38107 ⟨trivial, a38106, trivial, trivial⟩

theorem a38108 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38108 ⟨trivial, a38107, trivial⟩

theorem a38109 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0952.g38109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0952.g38110 ⟨a38109, a38108, trivial, trivial, trivial, trivial⟩

theorem a38111 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38111 ⟨a38110, a38102, trivial⟩

theorem a38112 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38112 ⟨trivial, trivial, trivial, trivial⟩

theorem a38113 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0952.g38113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38114 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38114 ⟨a38113, a38112, trivial⟩

theorem a38115 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38115 ⟨trivial, trivial, trivial, trivial⟩

theorem a38116 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0952.g38116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38117 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0952.g38117 ⟨a38116, a38115, trivial⟩

theorem a38118 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0952.g38118 ⟨trivial, a38117, trivial⟩

theorem a38119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0952.g38119 ⟨trivial, trivial, trivial, trivial⟩

theorem a38120 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0953.g38120 ⟨a38119, trivial⟩

theorem a38121 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38121 ⟨trivial, a38120, trivial⟩

theorem a38122 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38122 ⟨trivial, a38121, trivial⟩

theorem a38123 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0953.g38123 ⟨trivial, trivial, trivial⟩

theorem a38124 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38124 ⟨trivial, a38123, trivial⟩

theorem a38125 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0953.g38125 ⟨trivial, trivial, trivial, trivial⟩

theorem a38126 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38126 ⟨trivial, a38125, trivial⟩

theorem a38127 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 143 Block0953.g38127 ⟨trivial, a38126, a38124, a38122, trivial, trivial, trivial, trivial, trivial⟩

theorem a38128 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0953.g38128 ⟨a38127, a38118, trivial, trivial, a38114, trivial⟩

theorem a38129 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0953.g38129 ⟨a38128, trivial, trivial⟩

theorem a38130 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0953.g38130 ⟨trivial, trivial, trivial⟩

theorem a38131 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38131 ⟨trivial, a38130, trivial⟩

theorem a38132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0953.g38132 ⟨trivial, a38131, trivial, trivial⟩

theorem a38133 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0953.g38133 ⟨trivial, trivial, trivial, trivial⟩

theorem a38134 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38134 ⟨trivial, a38133, trivial⟩

theorem a38135 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0953.g38135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38136 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0953.g38136 ⟨a38135, a38134, trivial, trivial, a38132, trivial⟩

theorem a38137 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0953.g38137 ⟨a38136, a38129, trivial⟩

theorem a38138 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38138 ⟨trivial, a38137, trivial⟩

theorem a38139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0953.g38139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38140 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0953.g38140 ⟨a38139, trivial, trivial⟩

theorem a38141 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0953.g38141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38142 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0953.g38142 ⟨a38141, trivial, a38140, trivial⟩

theorem a38143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0953.g38143 ⟨trivial, trivial, trivial, trivial⟩

theorem a38144 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0953.g38144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0953.g38145 ⟨a38144, a38143, trivial⟩

theorem a38146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38146 ⟨trivial, a38145, trivial⟩

theorem a38147 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0953.g38147 ⟨trivial, trivial, trivial, trivial⟩

theorem a38148 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38148 ⟨trivial, a38147, trivial⟩

theorem a38149 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0953.g38149 ⟨trivial, a38148, trivial, trivial, trivial, trivial, trivial⟩

theorem a38150 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0953.g38150 ⟨a38149, a38146, trivial, trivial⟩

theorem a38151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0953.g38151 ⟨trivial, trivial, trivial⟩

theorem a38152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38152 ⟨trivial, a38151, trivial⟩

theorem a38153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0953.g38153 ⟨trivial, a38152, trivial, trivial⟩

theorem a38154 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38154 ⟨trivial, a38153, trivial⟩

theorem a38155 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0953.g38155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38156 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0953.g38156 ⟨a38155, a38154, a38150, trivial⟩

theorem a38157 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0953.g38157 ⟨trivial, a38156, trivial⟩

theorem a38158 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0953.g38158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38159 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0953.g38159 ⟨trivial, trivial, trivial⟩

theorem a38160 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38160 ⟨trivial, a38159, trivial⟩

theorem a38161 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0954.g38161 ⟨trivial, a38160, trivial, trivial, trivial⟩

theorem a38162 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0954.g38162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38163 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38163 ⟨trivial, a38162, trivial⟩

theorem a38164 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0954.g38164 ⟨trivial, a38163, trivial, a38161, trivial⟩

theorem a38165 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38165 ⟨trivial, a38164, trivial⟩

theorem a38166 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0954.g38166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38167 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0954.g38167 ⟨a38166, a38165, trivial, trivial, trivial, trivial, trivial, a38158, trivial⟩

theorem a38168 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0954.g38168 ⟨a38167, a38157, trivial, trivial, trivial, a38142, trivial⟩

theorem a38169 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0954.g38169 ⟨a38168, a38138, a38111, trivial⟩

theorem a38170 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0954.g38170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38171 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0954.g38171 ⟨a38170, trivial, trivial, trivial⟩

theorem a38172 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38172 ⟨trivial, a38171, trivial⟩

theorem a38173 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0954.g38173 ⟨a38172, a38169, trivial⟩

theorem a38174 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0954.g38174 ⟨trivial, trivial, trivial, trivial⟩

theorem a38175 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0954.g38175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38176 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0954.g38176 ⟨a38175, trivial, trivial⟩

theorem a38177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0954.g38177 ⟨trivial, trivial, a38176, trivial⟩

theorem a38178 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38178 ⟨trivial, a38177, trivial⟩

theorem a38179 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0954.g38179 ⟨trivial, trivial, trivial, trivial⟩

theorem a38180 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0954.g38180 ⟨trivial, trivial, trivial, a38179, trivial⟩

theorem a38181 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38181 ⟨trivial, a38180, trivial⟩

theorem a38182 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0954.g38182 ⟨trivial, a38181, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38183 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0954.g38183 ⟨a38182, a38178, trivial, a38174, trivial⟩

theorem a38184 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0954.g38184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38185 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0954.g38185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38186 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0954.g38186 ⟨a38185, trivial, trivial, trivial⟩

theorem a38187 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0954.g38187 ⟨trivial, trivial, a38186, trivial⟩

theorem a38188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0954.g38188 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0954.g38189 ⟨a38188, trivial, trivial⟩

theorem a38190 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0954.g38190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38191 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0954.g38191 ⟨a38190, trivial, a38189, trivial⟩

theorem a38192 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0954.g38192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38193 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0954.g38193 ⟨a38192, trivial, trivial⟩

theorem a38194 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0954.g38194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38195 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0954.g38195 ⟨a38194, trivial, a38193, trivial⟩

theorem a38196 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0954.g38196 ⟨trivial, a38195, trivial⟩

theorem a38197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0954.g38197 ⟨trivial, trivial, trivial⟩

theorem a38198 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0954.g38198 ⟨trivial, a38197, trivial, trivial⟩

theorem a38199 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0954.g38199 ⟨trivial, trivial, trivial, a38198, trivial⟩

theorem a38200 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38200 ⟨trivial, a38199, trivial⟩

theorem a38201 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0955.g38201 ⟨trivial, a38200, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38202 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0955.g38202 ⟨a38201, a38196, trivial, a38191, trivial⟩

theorem a38203 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38203 ⟨trivial, a38202, trivial⟩

theorem a38204 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0955.g38204 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38205 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0955.g38205 ⟨trivial, trivial, trivial, trivial⟩

theorem a38206 : GoodAt (mkPar 12 5) tab12 [5, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0955.g38206 ⟨trivial, trivial, trivial, a38205, trivial⟩

theorem a38207 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0955.g38207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38208 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0955.g38208 ⟨trivial, trivial, a38207, trivial⟩

theorem a38209 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0955.g38209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0955.g38210 ⟨trivial, trivial, trivial, trivial⟩

theorem a38211 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0955.g38211 ⟨trivial, a38210, trivial, trivial⟩

theorem a38212 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0955.g38212 ⟨trivial, trivial, trivial, a38211, trivial⟩

theorem a38213 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38213 ⟨trivial, a38212, trivial⟩

theorem a38214 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0955.g38214 ⟨trivial, a38213, trivial, trivial, a38209, trivial⟩

theorem a38215 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38215 ⟨trivial, a38214, trivial⟩

theorem a38216 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0955.g38216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38217 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 94 Block0955.g38217 ⟨a38216, a38215, a38208, trivial, a38206, trivial, trivial, trivial, trivial, a38204, trivial⟩

theorem a38218 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block0955.g38218 ⟨a38217, a38203, a38187, trivial, a38184, trivial, trivial, trivial, a38183, trivial⟩

theorem a38219 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0955.g38219 ⟨a38218, a38173, a38084, trivial, trivial, a38072, trivial⟩

theorem a38220 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0955.g38220 ⟨a38219, a38028, a37824, trivial⟩

theorem a38221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0955.g38221 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0955.g38222 ⟨a38221, trivial, trivial⟩

theorem a38223 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0955.g38223 ⟨a38222, trivial⟩

theorem a38224 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0955.g38224 ⟨a38223, trivial⟩

theorem a38225 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0955.g38225 ⟨trivial, trivial, trivial⟩

theorem a38226 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0955.g38226 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38227 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0955.g38227 ⟨a38226, trivial, trivial⟩

theorem a38228 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0955.g38228 ⟨a38227, trivial⟩

theorem a38229 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0955.g38229 ⟨trivial, a38228, a38225, trivial⟩

theorem a38230 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0955.g38230 ⟨a38229, a38224, trivial⟩

theorem a38231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0955.g38231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38232 ⟨trivial, a38231, trivial⟩

theorem a38233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0955.g38233 ⟨a38232, trivial⟩

theorem a38234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0955.g38234 ⟨a38233, trivial, trivial⟩

theorem a38235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0955.g38235 ⟨trivial, trivial, trivial, trivial⟩

theorem a38236 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0955.g38236 ⟨trivial, a38235, trivial⟩

theorem a38237 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0955.g38237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0955.g38238 ⟨a38237, a38236, trivial, trivial⟩

theorem a38239 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0955.g38239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
