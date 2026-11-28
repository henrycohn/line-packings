module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0852
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0853
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0854
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0855
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0212

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a34080 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0852.g34080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34081 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0852.g34081 ⟨a34080, trivial, trivial⟩

theorem a34082 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0852.g34082 ⟨a34081, trivial⟩

theorem a34083 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34083 ⟨trivial, trivial, trivial, trivial⟩

theorem a34084 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 111 Block0852.g34084 ⟨trivial, trivial, a34083, trivial, trivial, trivial, trivial, trivial⟩

theorem a34085 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0852.g34085 ⟨a34084, a34082, a34079, trivial, a34076, trivial⟩

theorem a34086 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0852.g34086 ⟨a34085, a34074, trivial⟩

theorem a34087 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0852.g34087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34088 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34088 ⟨trivial, a34087, trivial⟩

theorem a34089 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0852.g34089 ⟨trivial, a34088, trivial, trivial⟩

theorem a34090 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0852.g34090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34091 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0852.g34091 ⟨a34090, a34089, trivial, trivial⟩

theorem a34092 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0852.g34092 ⟨a34091, trivial⟩

theorem a34093 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0852.g34093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34094 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0852.g34094 ⟨a34093, trivial, trivial, trivial⟩

theorem a34095 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34095 ⟨trivial, trivial, trivial, trivial⟩

theorem a34096 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0852.g34096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34097 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34097 ⟨trivial, a34096, trivial⟩

theorem a34098 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0852.g34098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34099 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0852.g34099 ⟨a34098, a34097, trivial, trivial, a34095, trivial⟩

theorem a34100 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0852.g34100 ⟨a34099, a34094, trivial⟩

theorem a34101 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34101 ⟨trivial, a34100, trivial⟩

theorem a34102 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34102 ⟨trivial, a34101, trivial⟩

theorem a34103 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34103 ⟨trivial, trivial, trivial, trivial⟩

theorem a34104 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34104 ⟨trivial, trivial, trivial, trivial⟩

theorem a34105 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34105 ⟨trivial, trivial, trivial, trivial⟩

theorem a34106 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34106 ⟨trivial, a34105, trivial⟩

theorem a34107 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0852.g34107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34108 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0852.g34108 ⟨a34107, a34106, trivial, trivial⟩

theorem a34109 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34109 ⟨trivial, a34108, trivial⟩

theorem a34110 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0852.g34110 ⟨trivial, a34109, a34104, trivial⟩

theorem a34111 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34111 ⟨trivial, trivial, trivial, trivial⟩

theorem a34112 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0852.g34112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34113 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0852.g34113 ⟨a34112, a34111, trivial⟩

theorem a34114 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34114 ⟨trivial, a34113, trivial⟩

theorem a34115 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34115 ⟨trivial, trivial, trivial, trivial⟩

theorem a34116 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0852.g34116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34117 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0852.g34117 ⟨trivial, a34116, trivial⟩

theorem a34118 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0852.g34118 ⟨trivial, a34117, trivial, trivial⟩

theorem a34119 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0852.g34119 ⟨trivial, trivial, trivial, trivial⟩

theorem a34120 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34120 ⟨trivial, a34119, trivial⟩

theorem a34121 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0853.g34121 ⟨trivial, a34120, a34118, trivial, trivial, a34115, trivial⟩

theorem a34122 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0853.g34122 ⟨a34121, a34114, a34110, a34103, trivial, trivial⟩

theorem a34123 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0853.g34123 ⟨a34122, a34102, a34092, trivial⟩

theorem a34124 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0853.g34124 ⟨trivial, trivial, trivial⟩

theorem a34125 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34125 ⟨trivial, a34124, trivial⟩

theorem a34126 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0853.g34126 ⟨trivial, a34125, trivial, trivial, trivial⟩

theorem a34127 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34127 ⟨a34126, trivial, trivial⟩

theorem a34128 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0853.g34128 ⟨trivial, trivial, trivial, trivial⟩

theorem a34129 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34129 ⟨trivial, a34128, trivial⟩

theorem a34130 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34130 ⟨trivial, a34129, trivial⟩

theorem a34131 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0853.g34131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34132 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0853.g34132 ⟨a34131, a34130, trivial, trivial, trivial, trivial⟩

theorem a34133 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0853.g34133 ⟨a34132, a34127, trivial⟩

theorem a34134 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34134 ⟨trivial, a34133, trivial⟩

theorem a34135 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0853.g34135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34136 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34136 ⟨a34135, trivial, trivial⟩

theorem a34137 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0853.g34137 ⟨trivial, trivial, trivial⟩

theorem a34138 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0853.g34138 ⟨trivial, a34137, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34139 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0853.g34139 ⟨a34138, trivial, a34136, trivial⟩

theorem a34140 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0853.g34140 ⟨trivial, trivial, trivial⟩

theorem a34141 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34141 ⟨trivial, a34140, trivial⟩

theorem a34142 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0853.g34142 ⟨trivial, a34141, trivial, trivial⟩

theorem a34143 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34143 ⟨trivial, a34142, trivial⟩

theorem a34144 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34144 ⟨trivial, a34143, trivial⟩

theorem a34145 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0853.g34145 ⟨trivial, trivial, trivial⟩

theorem a34146 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0853.g34146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34147 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0853.g34147 ⟨a34146, trivial, trivial⟩

theorem a34148 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34148 ⟨trivial, a34147, trivial⟩

theorem a34149 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0853.g34149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34150 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0853.g34150 ⟨a34149, a34148, trivial, a34145, trivial⟩

theorem a34151 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34151 ⟨trivial, a34150, trivial⟩

theorem a34152 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0853.g34152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34153 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0853.g34153 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34154 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34154 ⟨trivial, a34153, trivial⟩

theorem a34155 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0853.g34155 ⟨trivial, a34154, trivial, trivial⟩

theorem a34156 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0853.g34156 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34157 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0853.g34157 ⟨trivial, a34156, trivial⟩

theorem a34158 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0853.g34158 ⟨trivial, a34157, a34155, trivial, trivial, trivial, a34152, trivial⟩

theorem a34159 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0853.g34159 ⟨a34158, a34151, a34144, trivial, a34139, trivial⟩

theorem a34160 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0854.g34160 ⟨a34159, a34134, a34123, trivial⟩

theorem a34161 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34161 ⟨trivial, trivial, trivial, trivial⟩

theorem a34162 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0854.g34162 ⟨trivial, trivial, a34161, trivial⟩

theorem a34163 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34163 ⟨trivial, a34162, trivial⟩

theorem a34164 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0854.g34164 ⟨a34163, a34160, trivial⟩

theorem a34165 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0854.g34165 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34166 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0854.g34166 ⟨a34165, trivial, trivial, trivial⟩

theorem a34167 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0854.g34167 ⟨trivial, trivial, a34166, trivial⟩

theorem a34168 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34168 ⟨trivial, trivial, trivial, trivial⟩

theorem a34169 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0854.g34169 ⟨trivial, trivial, a34168, trivial⟩

theorem a34170 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34170 ⟨trivial, a34169, trivial⟩

theorem a34171 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0854.g34171 ⟨trivial, a34170, a34167, trivial⟩

theorem a34172 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0854.g34172 ⟨a34171, a34164, a34086, trivial⟩

theorem a34173 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34174 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0854.g34174 ⟨a34173, trivial, trivial⟩

theorem a34175 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34176 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0854.g34176 ⟨trivial, trivial, a34175, trivial⟩

theorem a34177 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0854.g34177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34178 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 61 Block0854.g34178 ⟨trivial, trivial, trivial, trivial, a34177, trivial, trivial⟩

theorem a34179 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0854.g34179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34180 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0854.g34180 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34181 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0854.g34181 ⟨trivial, trivial, a34180, trivial⟩

theorem a34182 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34182 ⟨trivial, a34181, trivial⟩

theorem a34183 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0854.g34183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34184 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0854.g34184 ⟨a34183, a34182, a34179, a34178, trivial, trivial, trivial⟩

theorem a34185 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0854.g34185 ⟨a34184, a34176, a34174, trivial⟩

theorem a34186 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0854.g34186 ⟨trivial, trivial, trivial⟩

theorem a34187 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34187 ⟨trivial, a34186, trivial⟩

theorem a34188 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0854.g34188 ⟨trivial, a34187, trivial, trivial⟩

theorem a34189 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0854.g34189 ⟨trivial, trivial, a34188, trivial, trivial⟩

theorem a34190 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34190 ⟨trivial, trivial, trivial, trivial⟩

theorem a34191 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0854.g34191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34192 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0854.g34192 ⟨a34191, trivial, a34190, trivial⟩

theorem a34193 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0854.g34193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34194 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34194 ⟨trivial, trivial, trivial, trivial⟩

theorem a34195 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0854.g34195 ⟨trivial, trivial, trivial, trivial⟩

theorem a34196 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34196 ⟨trivial, a34195, trivial⟩

theorem a34197 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0854.g34197 ⟨trivial, a34196, trivial, a34194, trivial⟩

theorem a34198 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0854.g34198 ⟨trivial, a34197, trivial⟩

theorem a34199 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0854.g34199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34200 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0855.g34200 ⟨a34199, a34198, trivial, a34193, trivial, trivial, a34192, trivial⟩

theorem a34201 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0855.g34201 ⟨a34200, a34189, a34185, trivial⟩

theorem a34202 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0855.g34202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34203 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0855.g34203 ⟨trivial, trivial, trivial⟩

theorem a34204 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0855.g34204 ⟨trivial, trivial, a34203, trivial⟩

theorem a34205 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0855.g34205 ⟨trivial, trivial, a34204, trivial⟩

theorem a34206 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34206 ⟨trivial, trivial, trivial, trivial⟩

theorem a34207 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34207 ⟨trivial, a34206, trivial⟩

theorem a34208 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0855.g34208 ⟨trivial, a34207, a34205, trivial, trivial⟩

theorem a34209 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0855.g34209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34210 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34210 ⟨a34209, trivial, trivial⟩

theorem a34211 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0855.g34211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34212 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34212 ⟨a34211, trivial, trivial⟩

theorem a34213 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34213 ⟨trivial, a34212, trivial⟩

theorem a34214 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0855.g34214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34215 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0855.g34215 ⟨a34214, a34213, a34210, trivial⟩

theorem a34216 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0855.g34216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34217 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0855.g34217 ⟨a34216, trivial, trivial⟩

theorem a34218 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34218 ⟨trivial, trivial, trivial, trivial⟩

theorem a34219 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0855.g34219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34220 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34220 ⟨trivial, a34219, trivial⟩

theorem a34221 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0855.g34221 ⟨trivial, a34220, trivial, trivial, trivial, trivial, trivial⟩

theorem a34222 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0855.g34222 ⟨a34221, a34218, a34217, trivial⟩

theorem a34223 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34223 ⟨trivial, trivial, trivial, trivial⟩

theorem a34224 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0855.g34224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34225 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0855.g34225 ⟨a34224, a34223, trivial, trivial⟩

theorem a34226 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34226 ⟨trivial, trivial, trivial, trivial⟩

theorem a34227 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0855.g34227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34228 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34228 ⟨trivial, a34227, trivial⟩

theorem a34229 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0855.g34229 ⟨trivial, a34228, trivial, trivial, trivial, trivial, a34226, trivial⟩

theorem a34230 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0855.g34230 ⟨a34229, trivial, a34225, trivial⟩

theorem a34231 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34231 ⟨trivial, a34230, trivial⟩

theorem a34232 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34232 ⟨trivial, trivial, trivial, trivial⟩

theorem a34233 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0855.g34233 ⟨trivial, trivial, trivial, trivial⟩

theorem a34234 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34234 ⟨trivial, a34233, trivial⟩

theorem a34235 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0855.g34235 ⟨trivial, a34234, trivial, trivial, trivial⟩

theorem a34236 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0855.g34236 ⟨trivial, a34235, trivial⟩

theorem a34237 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0855.g34237 ⟨trivial, a34236, trivial, trivial, trivial, a34232, trivial⟩

theorem a34238 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0855.g34238 ⟨a34237, a34231, trivial, a34222, trivial⟩

theorem a34239 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 3, 0, 3, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0855.g34239 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
