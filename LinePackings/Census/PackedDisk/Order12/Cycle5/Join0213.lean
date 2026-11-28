module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0852
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0853
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0854
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0855
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0211
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0212

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34080 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0852.g34080 ⟨a34079, a34078, trivial, trivial, trivial⟩

theorem a34081 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0852.g34081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34082 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0852.g34082 ⟨a34081, trivial, trivial⟩

theorem a34083 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34083 ⟨trivial, a34082, trivial⟩

theorem a34084 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0852.g34084 ⟨trivial, a34083, trivial, trivial⟩

theorem a34085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34085 ⟨trivial, trivial, trivial, trivial⟩

theorem a34086 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0852.g34086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34087 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0852.g34087 ⟨a34086, trivial, trivial, trivial, trivial, trivial, trivial, a34085, trivial⟩

theorem a34088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0852.g34088 ⟨a34087, trivial, trivial⟩

theorem a34089 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34089 ⟨trivial, a34088, trivial⟩

theorem a34090 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0852.g34090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34091 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0852.g34091 ⟨a34090, a34089, a34084, trivial, trivial⟩

theorem a34092 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34092 ⟨trivial, a34091, trivial⟩

theorem a34093 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0852.g34093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34094 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0852.g34094 ⟨a34093, a34092, trivial, a34080, trivial⟩

theorem a34095 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34095 ⟨trivial, a34094, trivial⟩

theorem a34096 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0852.g34096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34097 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0852.g34097 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34098 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0852.g34098 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34099 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34099 ⟨trivial, a34098, trivial⟩

theorem a34100 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0852.g34100 ⟨trivial, a34099, trivial, trivial, a34097, trivial⟩

theorem a34101 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34101 ⟨trivial, a34100, trivial⟩

theorem a34102 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0852.g34102 ⟨trivial, a34101, trivial, trivial, trivial, trivial, trivial, a34096, trivial⟩

theorem a34103 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0852.g34103 ⟨a34102, a34095, a34072, trivial, trivial, trivial, a34070, trivial⟩

theorem a34104 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0852.g34104 ⟨a34103, a34057, trivial, trivial, a33952, trivial⟩

theorem a34105 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0852.g34105 ⟨a34104, a33885, trivial⟩

theorem a34106 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0852.g34106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34107 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0852.g34107 ⟨a34106, trivial, trivial⟩

theorem a34108 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34108 ⟨trivial, a34107, trivial⟩

theorem a34109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0852.g34109 ⟨trivial, a34108, trivial, trivial, trivial⟩

theorem a34110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0852.g34110 ⟨a34109, trivial, trivial⟩

theorem a34111 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34111 ⟨trivial, trivial, trivial, trivial⟩

theorem a34112 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34112 ⟨trivial, a34111, trivial⟩

theorem a34113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0852.g34113 ⟨trivial, a34112, trivial, trivial, trivial, trivial⟩

theorem a34114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0852.g34114 ⟨a34113, a34110, trivial⟩

theorem a34115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34115 ⟨trivial, trivial, trivial, trivial⟩

theorem a34116 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34116 ⟨trivial, trivial, trivial, trivial⟩

theorem a34117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34117 ⟨trivial, trivial, trivial, trivial⟩

theorem a34118 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34118 ⟨trivial, a34117, trivial⟩

theorem a34119 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0852.g34119 ⟨trivial, a34118, a34116, trivial⟩

theorem a34120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34120 ⟨trivial, a34119, trivial⟩

theorem a34121 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0853.g34121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34122 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0853.g34122 ⟨a34121, a34120, trivial, trivial, a34115, trivial⟩

theorem a34123 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0853.g34123 ⟨a34122, a34114, trivial⟩

theorem a34124 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0853.g34124 ⟨a34123, trivial⟩

theorem a34125 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0853.g34125 ⟨a34124, a34105, trivial⟩

theorem a34126 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0853.g34126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34127 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34127 ⟨a34126, trivial, trivial⟩

theorem a34128 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0853.g34128 ⟨trivial, trivial, a34127, trivial⟩

theorem a34129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0853.g34129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34130 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0853.g34130 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34131 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0853.g34131 ⟨trivial, trivial, a34130, trivial⟩

theorem a34132 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34132 ⟨trivial, a34131, trivial⟩

theorem a34133 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0853.g34133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34134 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0853.g34134 ⟨a34133, a34132, trivial, trivial, trivial, trivial, trivial, a34129, trivial⟩

theorem a34135 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34135 ⟨a34134, trivial, trivial⟩

theorem a34136 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34136 ⟨trivial, a34135, trivial⟩

theorem a34137 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0853.g34137 ⟨trivial, trivial, trivial, trivial⟩

theorem a34138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0853.g34138 ⟨trivial, trivial, trivial, trivial⟩

theorem a34139 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34139 ⟨trivial, a34138, trivial⟩

theorem a34140 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0853.g34140 ⟨trivial, a34139, trivial, trivial⟩

theorem a34141 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34141 ⟨trivial, a34140, trivial⟩

theorem a34142 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 87 Block0853.g34142 ⟨trivial, a34141, trivial, a34137, trivial, trivial, trivial, trivial⟩

theorem a34143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0853.g34143 ⟨a34142, a34136, a34128, trivial, trivial⟩

theorem a34144 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34144 ⟨a34143, trivial, trivial⟩

theorem a34145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0853.g34145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34146 ⟨a34145, trivial, trivial⟩

theorem a34147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0853.g34147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34148 ⟨a34147, trivial, trivial⟩

theorem a34149 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34149 ⟨trivial, a34148, trivial⟩

theorem a34150 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0853.g34150 ⟨trivial, a34149, trivial, trivial⟩

theorem a34151 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34151 ⟨trivial, a34150, trivial⟩

theorem a34152 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0853.g34152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0853.g34153 ⟨a34152, a34151, trivial, trivial, a34146, trivial⟩

theorem a34154 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0853.g34154 ⟨a34153, a34144, trivial⟩

theorem a34155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0853.g34155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34156 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0853.g34156 ⟨trivial, trivial, trivial, trivial⟩

theorem a34157 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0853.g34157 ⟨trivial, trivial, trivial, trivial⟩

theorem a34158 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34158 ⟨trivial, a34157, trivial⟩

theorem a34159 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0853.g34159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34160 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0854.g34160 ⟨a34159, a34158, a34156, trivial, trivial, trivial, a34155, trivial⟩

theorem a34161 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0854.g34161 ⟨a34160, trivial, trivial⟩

theorem a34162 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0854.g34162 ⟨trivial, trivial, trivial⟩

theorem a34163 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34163 ⟨trivial, trivial, trivial, trivial⟩

theorem a34164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34164 ⟨trivial, trivial, trivial, trivial⟩

theorem a34165 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0854.g34165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34164, trivial⟩

theorem a34166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0854.g34166 ⟨a34165, a34163, a34162, trivial⟩

theorem a34167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34167 ⟨trivial, a34166, trivial⟩

theorem a34168 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34169 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34169 ⟨trivial, a34168, trivial⟩

theorem a34170 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0854.g34170 ⟨trivial, a34169, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34171 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0854.g34171 ⟨a34170, a34167, trivial, trivial⟩

theorem a34172 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34172 ⟨trivial, a34171, trivial⟩

theorem a34173 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34173 ⟨trivial, a34172, trivial⟩

theorem a34174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34175 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34175 ⟨trivial, trivial, trivial, trivial⟩

theorem a34176 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34176 ⟨trivial, a34175, trivial⟩

theorem a34177 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0854.g34177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34178 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0854.g34178 ⟨a34177, a34176, trivial, trivial, trivial, trivial, trivial, a34174, trivial⟩

theorem a34179 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0854.g34179 ⟨a34178, trivial, trivial⟩

theorem a34180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34180 ⟨trivial, a34179, trivial⟩

theorem a34181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34181 ⟨trivial, trivial, trivial, trivial⟩

theorem a34182 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34182 ⟨trivial, a34181, trivial⟩

theorem a34183 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0854.g34183 ⟨trivial, a34182, trivial, trivial⟩

theorem a34184 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34185 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34185 ⟨trivial, a34184, trivial⟩

theorem a34186 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0854.g34186 ⟨trivial, a34185, trivial, trivial, trivial⟩

theorem a34187 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34187 ⟨trivial, a34186, trivial⟩

theorem a34188 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34188 ⟨trivial, a34187, trivial⟩

theorem a34189 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34189 ⟨trivial, trivial, trivial, trivial⟩

theorem a34190 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34190 ⟨trivial, a34189, trivial⟩

theorem a34191 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0854.g34191 ⟨trivial, a34190, a34188, trivial, trivial, trivial, trivial, a34183, trivial⟩

theorem a34192 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0854.g34192 ⟨a34191, a34180, a34173, trivial, trivial, a34161, trivial⟩

theorem a34193 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0854.g34193 ⟨a34192, trivial, trivial⟩

theorem a34194 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0854.g34194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0854.g34195 ⟨a34194, trivial, trivial⟩

theorem a34196 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34196 ⟨trivial, a34195, trivial⟩

theorem a34197 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0854.g34197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0854.g34198 ⟨a34197, a34196, trivial, trivial⟩

theorem a34199 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0854.g34199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34200 ⟨a34199, trivial, trivial⟩

theorem a34201 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34201 ⟨trivial, a34200, trivial⟩

theorem a34202 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0855.g34202 ⟨trivial, a34201, trivial, trivial⟩

theorem a34203 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34203 ⟨trivial, a34202, trivial⟩

theorem a34204 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0855.g34204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0855.g34205 ⟨a34204, a34203, trivial, trivial, a34198, trivial⟩

theorem a34206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0855.g34206 ⟨a34205, a34193, trivial⟩

theorem a34207 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0855.g34207 ⟨trivial, trivial, trivial⟩

theorem a34208 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34208 ⟨trivial, a34207, trivial⟩

theorem a34209 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0855.g34209 ⟨a34208, a34206, trivial⟩

theorem a34210 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0855.g34210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 119 Block0855.g34211 ⟨trivial, trivial, trivial, a34210, trivial, trivial, trivial, trivial⟩

theorem a34212 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34212 ⟨a34211, trivial, trivial⟩

theorem a34213 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0855.g34213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34214 ⟨a34213, trivial, trivial⟩

theorem a34215 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34215 ⟨trivial, a34214, trivial⟩

theorem a34216 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0855.g34216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34217 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0855.g34217 ⟨a34216, a34215, a34212, trivial⟩

theorem a34218 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0855.g34218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34219 ⟨a34218, trivial, trivial⟩

theorem a34220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34220 ⟨trivial, a34219, trivial⟩

theorem a34221 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0855.g34221 ⟨trivial, a34220, trivial, trivial⟩

theorem a34222 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34222 ⟨trivial, a34221, trivial⟩

theorem a34223 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0855.g34223 ⟨trivial, trivial, a34222, trivial⟩

theorem a34224 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0855.g34224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34225 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34225 ⟨trivial, trivial, trivial, trivial⟩

theorem a34226 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34226 ⟨trivial, trivial, trivial, trivial⟩

theorem a34227 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34227 ⟨trivial, a34226, trivial⟩

theorem a34228 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0855.g34228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34229 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0855.g34229 ⟨a34228, a34227, a34225, trivial, trivial, trivial, trivial, a34224, trivial⟩

theorem a34230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34230 ⟨a34229, trivial, trivial⟩

theorem a34231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34231 ⟨trivial, a34230, trivial⟩

theorem a34232 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0855.g34232 ⟨trivial, trivial, trivial⟩

theorem a34233 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0855.g34233 ⟨trivial, a34232, trivial, trivial⟩

theorem a34234 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34234 ⟨trivial, a34233, trivial⟩

theorem a34235 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0855.g34235 ⟨trivial, a34234, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34236 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0855.g34236 ⟨a34235, a34231, trivial, trivial⟩

theorem a34237 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0855.g34237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34238 ⟨a34237, trivial, trivial⟩

theorem a34239 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34239 ⟨trivial, a34238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
