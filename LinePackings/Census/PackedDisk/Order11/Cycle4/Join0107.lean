module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0428
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0429
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0430
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0431
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0106

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a17120 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0428.g17120 ⟨a17119, a17107, trivial⟩

theorem a17121 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0428.g17121 ⟨trivial, trivial, trivial, trivial⟩

theorem a17122 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17122 ⟨trivial, a17121, trivial⟩

theorem a17123 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17123 ⟨trivial, a17122, trivial⟩

theorem a17124 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0428.g17124 ⟨a17123, a17120, trivial⟩

theorem a17125 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0428.g17125 ⟨trivial, trivial, trivial, trivial⟩

theorem a17126 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17127 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17127 ⟨trivial, a17126, trivial⟩

theorem a17128 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0428.g17128 ⟨trivial, a17127, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17129 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0428.g17129 ⟨a17128, a17125, trivial, trivial⟩

theorem a17130 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17130 ⟨trivial, a17129, trivial⟩

theorem a17131 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0428.g17131 ⟨trivial, trivial, trivial, trivial⟩

theorem a17132 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0428.g17132 ⟨trivial, trivial, trivial, trivial⟩

theorem a17133 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0428.g17133 ⟨trivial, trivial, a17132, trivial⟩

theorem a17134 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0428.g17134 ⟨trivial, trivial, a17133, trivial⟩

theorem a17135 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17136 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0428.g17136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17137 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17137 ⟨trivial, a17136, trivial⟩

theorem a17138 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0428.g17138 ⟨trivial, a17137, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17139 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0428.g17139 ⟨a17138, trivial, a17135, trivial, trivial⟩

theorem a17140 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0428.g17140 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17141 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17141 ⟨trivial, a17140, trivial⟩

theorem a17142 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0428.g17142 ⟨trivial, a17141, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17143 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0428.g17143 ⟨a17142, trivial, trivial, trivial⟩

theorem a17144 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17144 ⟨trivial, a17143, trivial⟩

theorem a17145 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17146 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17147 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17147 ⟨trivial, a17146, trivial⟩

theorem a17148 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0428.g17148 ⟨trivial, a17147, trivial, trivial, trivial, trivial⟩

theorem a17149 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17149 ⟨trivial, a17148, trivial⟩

theorem a17150 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0428.g17150 ⟨trivial, a17149, trivial, trivial, trivial, trivial, a17145, trivial⟩

theorem a17151 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0428.g17151 ⟨a17150, a17144, a17139, trivial⟩

theorem a17152 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0428.g17152 ⟨trivial, a17151, trivial⟩

theorem a17153 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17154 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0428.g17154 ⟨trivial, trivial, a17153, trivial⟩

theorem a17155 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0428.g17155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17156 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0428.g17156 ⟨a17155, trivial⟩

theorem a17157 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0428.g17157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17158 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0428.g17158 ⟨trivial, trivial, trivial, trivial⟩

theorem a17159 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0428.g17159 ⟨trivial, a17158, trivial, trivial, trivial, trivial⟩

theorem a17160 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17160 ⟨trivial, a17159, trivial⟩

theorem a17161 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0429.g17161 ⟨trivial, a17160, trivial, a17157, trivial⟩

theorem a17162 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0429.g17162 ⟨a17161, trivial⟩

theorem a17163 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block0429.g17163 ⟨trivial, a17162, a17156, trivial, a17154, trivial⟩

theorem a17164 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0429.g17164 ⟨a17163, a17152, a17134, a17131, a17130, trivial⟩

theorem a17165 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0429.g17165 ⟨a17164, a17124, a17089, trivial⟩

theorem a17166 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0429.g17166 ⟨a17165, trivial⟩

theorem a17167 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0429.g17167 ⟨trivial, trivial, trivial⟩

theorem a17168 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0429.g17168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17169 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0429.g17169 ⟨a17168, a17167, trivial⟩

theorem a17170 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0429.g17170 ⟨trivial, trivial, a17169, trivial⟩

theorem a17171 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0429.g17171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17172 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0429.g17172 ⟨trivial, trivial, a17171, trivial⟩

theorem a17173 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0429.g17173 ⟨trivial, trivial, a17172, trivial⟩

theorem a17174 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17174 ⟨trivial, a17173, trivial⟩

theorem a17175 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0429.g17175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17176 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17176 ⟨trivial, a17175, trivial⟩

theorem a17177 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0429.g17177 ⟨trivial, a17176, trivial, trivial, trivial, trivial, trivial⟩

theorem a17178 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0429.g17178 ⟨a17177, a17174, trivial, trivial, trivial, trivial⟩

theorem a17179 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0429.g17179 ⟨a17178, trivial, trivial⟩

theorem a17180 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0429.g17180 ⟨trivial, trivial, trivial⟩

theorem a17181 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0429.g17181 ⟨trivial, a17180, trivial, trivial⟩

theorem a17182 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0429.g17182 ⟨trivial, trivial, trivial, trivial⟩

theorem a17183 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0429.g17183 ⟨trivial, trivial, a17182, trivial⟩

theorem a17184 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17184 ⟨trivial, a17183, trivial⟩

theorem a17185 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0429.g17185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17186 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0429.g17186 ⟨a17185, a17184, trivial, trivial, trivial⟩

theorem a17187 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17187 ⟨trivial, a17186, trivial⟩

theorem a17188 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0429.g17188 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17189 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0429.g17189 ⟨trivial, trivial, trivial, trivial⟩

theorem a17190 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17190 ⟨trivial, a17189, trivial⟩

theorem a17191 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0429.g17191 ⟨trivial, a17190, trivial, trivial, trivial, trivial⟩

theorem a17192 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17192 ⟨trivial, a17191, trivial⟩

theorem a17193 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0429.g17193 ⟨trivial, a17192, trivial, trivial, trivial, trivial, a17188, trivial⟩

theorem a17194 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0429.g17194 ⟨a17193, a17187, a17181, trivial, trivial, trivial⟩

theorem a17195 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0429.g17195 ⟨a17194, a17179, trivial⟩

theorem a17196 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0429.g17196 ⟨trivial, trivial, trivial⟩

theorem a17197 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0429.g17197 ⟨trivial, a17196, trivial⟩

theorem a17198 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0429.g17198 ⟨trivial, trivial, trivial⟩

theorem a17199 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0429.g17199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17200 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17200 ⟨trivial, a17199, trivial⟩

theorem a17201 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17201 ⟨trivial, a17200, trivial⟩

theorem a17202 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0430.g17202 ⟨trivial, trivial, trivial⟩

theorem a17203 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0430.g17203 ⟨trivial, trivial, a17202, trivial⟩

theorem a17204 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17204 ⟨trivial, a17203, trivial⟩

theorem a17205 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0430.g17205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17206 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0430.g17206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17207 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17207 ⟨trivial, a17206, trivial⟩

theorem a17208 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0430.g17208 ⟨trivial, a17207, trivial, trivial, trivial, trivial, a17205, trivial⟩

theorem a17209 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0430.g17209 ⟨a17208, a17204, a17201, a17198, trivial, trivial, trivial⟩

theorem a17210 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0430.g17210 ⟨a17209, a17197, trivial, trivial⟩

theorem a17211 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0430.g17211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17212 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0430.g17212 ⟨a17211, trivial, trivial, trivial⟩

theorem a17213 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0430.g17213 ⟨trivial, trivial, trivial, trivial⟩

theorem a17214 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17214 ⟨trivial, a17213, trivial⟩

theorem a17215 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17215 ⟨trivial, a17214, trivial⟩

theorem a17216 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17216 ⟨trivial, a17215, trivial⟩

theorem a17217 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0430.g17217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17218 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0430.g17218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17219 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17219 ⟨trivial, a17218, trivial⟩

theorem a17220 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0430.g17220 ⟨trivial, a17219, trivial, trivial, trivial, trivial, trivial, a17217, trivial⟩

theorem a17221 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0430.g17221 ⟨a17220, a17216, trivial, trivial, a17212, trivial⟩

theorem a17222 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0430.g17222 ⟨a17221, a17210, trivial⟩

theorem a17223 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17223 ⟨trivial, a17222, trivial⟩

theorem a17224 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0430.g17224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17225 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0430.g17225 ⟨a17224, trivial, trivial, trivial⟩

theorem a17226 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0430.g17226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17227 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0430.g17227 ⟨a17226, a17225, trivial⟩

theorem a17228 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0430.g17228 ⟨trivial, trivial, trivial, trivial⟩

theorem a17229 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0430.g17229 ⟨trivial, trivial, trivial, trivial⟩

theorem a17230 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0430.g17230 ⟨trivial, trivial, trivial, trivial⟩

theorem a17231 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17231 ⟨trivial, a17230, trivial⟩

theorem a17232 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0430.g17232 ⟨trivial, a17231, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17233 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0430.g17233 ⟨a17232, a17229, trivial, trivial⟩

theorem a17234 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0430.g17234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17235 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0430.g17235 ⟨a17234, trivial, trivial, trivial⟩

theorem a17236 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17236 ⟨trivial, a17235, trivial⟩

theorem a17237 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0430.g17237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17238 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0430.g17238 ⟨trivial, a17237, trivial⟩

theorem a17239 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0430.g17239 ⟨trivial, a17238, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17240 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0431.g17240 ⟨a17239, a17236, a17233, trivial⟩

theorem a17241 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17241 ⟨trivial, a17240, trivial⟩

theorem a17242 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0431.g17242 ⟨trivial, trivial, trivial, trivial⟩

theorem a17243 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0431.g17243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17244 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17244 ⟨trivial, a17243, trivial⟩

theorem a17245 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0431.g17245 ⟨trivial, a17244, trivial, trivial, trivial⟩

theorem a17246 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17246 ⟨trivial, a17245, trivial⟩

theorem a17247 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0431.g17247 ⟨trivial, a17246, trivial, trivial, trivial, trivial, trivial, a17242, trivial⟩

theorem a17248 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block0431.g17248 ⟨a17247, a17241, trivial, a17228, trivial, a17227, trivial⟩

theorem a17249 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0431.g17249 ⟨a17248, a17223, a17195, trivial⟩

theorem a17250 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0431.g17250 ⟨trivial, trivial, trivial⟩

theorem a17251 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17251 ⟨trivial, a17250, trivial⟩

theorem a17252 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0431.g17252 ⟨trivial, a17251, trivial, trivial⟩

theorem a17253 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17253 ⟨trivial, a17252, trivial⟩

theorem a17254 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0431.g17254 ⟨a17253, a17249, trivial⟩

theorem a17255 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0431.g17255 ⟨trivial, trivial, trivial, trivial⟩

theorem a17256 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17256 ⟨trivial, a17255, trivial⟩

theorem a17257 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0431.g17257 ⟨trivial, a17256, trivial, trivial, trivial, trivial, trivial⟩

theorem a17258 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0431.g17258 ⟨a17257, trivial, trivial⟩

theorem a17259 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0431.g17259 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17260 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0431.g17260 ⟨a17259, a17258, trivial⟩

theorem a17261 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0431.g17261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17262 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0431.g17262 ⟨a17261, trivial, trivial, trivial⟩

theorem a17263 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17263 ⟨trivial, a17262, trivial⟩

theorem a17264 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17264 ⟨trivial, a17263, trivial⟩

theorem a17265 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0431.g17265 ⟨trivial, trivial, trivial, trivial⟩

theorem a17266 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17266 ⟨trivial, a17265, trivial⟩

theorem a17267 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0431.g17267 ⟨trivial, a17266, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17268 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0431.g17268 ⟨a17267, a17264, a17260, trivial⟩

theorem a17269 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0431.g17269 ⟨trivial, trivial, trivial⟩

theorem a17270 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17270 ⟨trivial, a17269, trivial⟩

theorem a17271 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0431.g17271 ⟨trivial, a17270, trivial, trivial⟩

theorem a17272 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0431.g17272 ⟨trivial, trivial, a17271, trivial⟩

theorem a17273 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0431.g17273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17274 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0431.g17274 ⟨a17273, trivial, trivial, trivial⟩

theorem a17275 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0431.g17275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17276 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0431.g17276 ⟨trivial, a17275, trivial⟩

theorem a17277 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0431.g17277 ⟨trivial, a17276, trivial, trivial, trivial, trivial, trivial⟩

theorem a17278 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0431.g17278 ⟨a17277, a17274, trivial⟩

theorem a17279 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0431.g17279 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
