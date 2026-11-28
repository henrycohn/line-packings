module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0428
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0429
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0430
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0431
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0070
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0081
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0091
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0096
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0100
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0102
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0104
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0105
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0106

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a17120 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0428.g17120 ⟨trivial, a17119, trivial⟩

theorem a17121 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0428.g17121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17122 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0428.g17122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17123 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17123 ⟨a17122, trivial⟩

theorem a17124 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0428.g17124 ⟨a17123, trivial, trivial, trivial, trivial, trivial, trivial, a17121, trivial⟩

theorem a17125 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0428.g17125 ⟨a17124, a17120, a17086, a17084, trivial, a17083, trivial⟩

theorem a17126 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17126 ⟨a17125, trivial⟩

theorem a17127 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0428.g17127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17128 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17128 ⟨a17127, trivial⟩

theorem a17129 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0428.g17129 ⟨a17128, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17130 : GoodAt (mkPar 12 5) tab12 [7, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17130 ⟨a17129, trivial⟩

theorem a17131 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0428.g17131 ⟨a17130, a17126, trivial, trivial, trivial, trivial, trivial, a17067, trivial⟩

theorem a17132 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0428.g17132 ⟨a17131, a17045, trivial, trivial, trivial, trivial, trivial, a16857, trivial⟩

theorem a17133 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0428.g17133 ⟨a17132, a16788, a16346, a16341, trivial, trivial, trivial, a16321, trivial⟩

theorem a17134 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 4 Block0428.g17134 ⟨a17133, a16149, a15394, a15383, trivial, a15369, a15367, trivial⟩

theorem a17135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0428.g17135 ⟨a17134, a14692, a13012, a13006, a13003, trivial⟩

theorem a17136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0428.g17136 ⟨a17135, a11313, trivial⟩

theorem a17137 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0428.g17137 ⟨trivial, trivial, trivial⟩

theorem a17138 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0428.g17138 ⟨trivial, trivial, a17137, trivial⟩

theorem a17139 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0428.g17139 ⟨a17138, trivial, trivial⟩

theorem a17140 : GoodAt (mkPar 12 5) tab12 [1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0428.g17140 ⟨a17139, trivial, trivial⟩

theorem a17141 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0428.g17141 ⟨trivial, trivial, trivial, trivial⟩

theorem a17142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17142 ⟨a17141, trivial⟩

theorem a17143 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17143 ⟨a17142, trivial⟩

theorem a17144 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17144 ⟨a17143, trivial⟩

theorem a17145 : GoodAt (mkPar 12 5) tab12 [2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0428.g17145 ⟨a17144, trivial⟩

theorem a17146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0428.g17146 ⟨trivial, trivial, trivial⟩

theorem a17147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0428.g17147 ⟨trivial, a17146, trivial⟩

theorem a17148 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0428.g17148 ⟨trivial, trivial, trivial⟩

theorem a17149 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0428.g17149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17150 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0428.g17150 ⟨a17149, trivial, a17148, trivial⟩

theorem a17151 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0428.g17151 ⟨trivial, trivial, trivial⟩

theorem a17152 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0428.g17152 ⟨trivial, a17151, trivial⟩

theorem a17153 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0428.g17153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17154 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0428.g17154 ⟨trivial, trivial, trivial, trivial, trivial, a17153, trivial⟩

theorem a17155 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0428.g17155 ⟨a17154, a17152, trivial, trivial, trivial, a17150, trivial⟩

theorem a17156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0428.g17156 ⟨a17155, a17147, trivial, trivial⟩

theorem a17157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0428.g17157 ⟨trivial, a17156, trivial⟩

theorem a17158 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0428.g17158 ⟨trivial, trivial, trivial, trivial⟩

theorem a17159 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0428.g17159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0429.g17160 ⟨a17159, a17158, trivial, trivial⟩

theorem a17161 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0429.g17161 ⟨trivial, trivial, trivial⟩

theorem a17162 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17162 ⟨trivial, a17161, trivial⟩

theorem a17163 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0429.g17163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17164 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0429.g17164 ⟨a17163, a17162, trivial, trivial, trivial⟩

theorem a17165 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17165 ⟨trivial, a17164, trivial⟩

theorem a17166 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0429.g17166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17167 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0429.g17167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17166, trivial⟩

theorem a17168 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0429.g17168 ⟨a17167, a17165, trivial, trivial, trivial, a17160, trivial⟩

theorem a17169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0429.g17169 ⟨a17168, a17157, trivial, trivial⟩

theorem a17170 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0429.g17170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17171 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0429.g17171 ⟨a17170, trivial, trivial, trivial⟩

theorem a17172 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17172 ⟨trivial, a17171, trivial⟩

theorem a17173 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0429.g17173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0429.g17174 ⟨a17173, a17172, trivial, trivial, trivial⟩

theorem a17175 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0429.g17175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17176 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0429.g17176 ⟨a17175, trivial, trivial, trivial, trivial⟩

theorem a17177 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17177 ⟨trivial, a17176, trivial⟩

theorem a17178 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0429.g17178 ⟨trivial, a17177, trivial, trivial, trivial⟩

theorem a17179 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17179 ⟨trivial, a17178, trivial⟩

theorem a17180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0429.g17180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0429.g17181 ⟨a17180, a17179, trivial, trivial, a17174, trivial⟩

theorem a17182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0429.g17182 ⟨a17181, a17169, trivial⟩

theorem a17183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0429.g17183 ⟨a17182, trivial⟩

theorem a17184 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0429.g17184 ⟨trivial, trivial, trivial⟩

theorem a17185 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17185 ⟨trivial, a17184, trivial⟩

theorem a17186 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17186 ⟨trivial, a17185, trivial⟩

theorem a17187 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0429.g17187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17188 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0429.g17188 ⟨a17187, trivial, trivial, trivial, a17186, trivial⟩

theorem a17189 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0429.g17189 ⟨a17188, trivial, trivial, trivial⟩

theorem a17190 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0429.g17190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0429.g17191 ⟨a17190, trivial, trivial, trivial, trivial⟩

theorem a17192 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0429.g17192 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17193 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0429.g17193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17194 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0429.g17194 ⟨a17193, trivial, trivial, trivial, a17192, trivial⟩

theorem a17195 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0429.g17195 ⟨a17194, trivial, a17191, trivial⟩

theorem a17196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0429.g17196 ⟨trivial, a17195, trivial⟩

theorem a17197 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0429.g17197 ⟨trivial, trivial, trivial, trivial⟩

theorem a17198 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0429.g17198 ⟨a17197, a17196, trivial⟩

theorem a17199 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0429.g17199 ⟨trivial, trivial, trivial, trivial⟩

theorem a17200 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0430.g17201 ⟨a17200, trivial, trivial, trivial, a17199, trivial⟩

theorem a17202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0430.g17203 ⟨a17202, a17201, trivial⟩

theorem a17204 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0430.g17204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17205 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0430.g17205 ⟨trivial, trivial, trivial⟩

theorem a17206 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17206 ⟨trivial, a17205, trivial⟩

theorem a17207 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17208 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0430.g17208 ⟨trivial, trivial, a17207, trivial⟩

theorem a17209 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0430.g17209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17208, trivial⟩

theorem a17210 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0430.g17210 ⟨a17209, a17206, a17204, trivial, a17203, trivial⟩

theorem a17211 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0430.g17211 ⟨trivial, trivial, trivial, trivial⟩

theorem a17212 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17212 ⟨trivial, a17211, trivial⟩

theorem a17213 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0430.g17213 ⟨trivial, a17212, trivial, trivial, trivial, trivial, trivial⟩

theorem a17214 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0430.g17214 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17215 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17215 ⟨trivial, a17214, trivial⟩

theorem a17216 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0430.g17216 ⟨trivial, a17215, trivial, trivial, trivial, trivial, a17213, trivial⟩

theorem a17217 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0430.g17217 ⟨a17216, trivial, trivial, a17210, trivial⟩

theorem a17218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0430.g17218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17219 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17220 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0430.g17220 ⟨a17219, trivial, trivial, a17218, trivial⟩

theorem a17221 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17221 ⟨trivial, a17220, trivial⟩

theorem a17222 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17222 ⟨trivial, a17221, trivial⟩

theorem a17223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0430.g17223 ⟨trivial, trivial, trivial, trivial⟩

theorem a17224 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17225 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0430.g17225 ⟨a17224, trivial, trivial, trivial, a17223, trivial⟩

theorem a17226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17227 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0430.g17227 ⟨trivial, trivial, trivial, trivial, trivial, a17226, trivial⟩

theorem a17228 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0430.g17228 ⟨a17227, trivial, a17225, trivial⟩

theorem a17229 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17229 ⟨trivial, a17228, trivial⟩

theorem a17230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0430.g17230 ⟨trivial, trivial, trivial, trivial⟩

theorem a17231 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0430.g17231 ⟨trivial, trivial, trivial, trivial, trivial, a17230, trivial⟩

theorem a17232 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0430.g17232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17233 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17233 ⟨trivial, a17232, trivial⟩

theorem a17234 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0430.g17234 ⟨trivial, a17233, trivial, trivial, a17231, trivial⟩

theorem a17235 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0430.g17235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17236 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17236 ⟨trivial, a17235, trivial⟩

theorem a17237 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0430.g17237 ⟨trivial, a17236, trivial⟩

theorem a17238 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0430.g17238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17239 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0430.g17239 ⟨trivial, trivial, trivial, a17238, trivial⟩

theorem a17240 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17240 ⟨trivial, a17239, trivial⟩

theorem a17241 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0431.g17241 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17242 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0431.g17242 ⟨trivial, trivial, trivial, trivial, trivial, a17241, trivial⟩

theorem a17243 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0431.g17243 ⟨a17242, a17240, a17237, trivial, trivial, trivial, a17234, trivial⟩

theorem a17244 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0431.g17244 ⟨a17243, a17229, a17222, trivial, trivial, trivial, a17217, trivial⟩

theorem a17245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0431.g17245 ⟨a17244, a17198, a17189, trivial, trivial⟩

theorem a17246 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0431.g17246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17247 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0431.g17247 ⟨a17246, trivial, trivial, trivial, trivial⟩

theorem a17248 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17248 ⟨trivial, a17247, trivial⟩

theorem a17249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0431.g17249 ⟨a17248, a17245, trivial⟩

theorem a17250 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0431.g17250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17251 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0431.g17251 ⟨a17250, trivial, trivial, trivial⟩

theorem a17252 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0431.g17252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17253 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0431.g17253 ⟨trivial, trivial, a17252, trivial⟩

theorem a17254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0431.g17254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17255 ⟨trivial, a17254, trivial⟩

theorem a17256 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0431.g17256 ⟨trivial, trivial, trivial, trivial, a17255, trivial⟩

theorem a17257 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0431.g17257 ⟨trivial, trivial, trivial, a17256, trivial⟩

theorem a17258 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0431.g17258 ⟨trivial, trivial, trivial, trivial⟩

theorem a17259 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0431.g17259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0431.g17260 ⟨trivial, trivial, trivial, trivial⟩

theorem a17261 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0431.g17261 ⟨trivial, trivial, trivial, trivial, a17260, trivial⟩

theorem a17262 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0431.g17262 ⟨trivial, trivial, a17261, trivial⟩

theorem a17263 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17263 ⟨trivial, a17262, trivial⟩

theorem a17264 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0431.g17264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17265 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0431.g17265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a17264, trivial⟩

theorem a17266 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0431.g17266 ⟨a17265, a17263, a17259, a17258, trivial, trivial, trivial, a17257, trivial⟩

theorem a17267 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0431.g17267 ⟨a17266, a17253, a17251, trivial, trivial⟩

theorem a17268 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0431.g17268 ⟨trivial, trivial, trivial⟩

theorem a17269 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0431.g17269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17270 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0431.g17270 ⟨a17269, trivial, trivial, trivial, trivial⟩

theorem a17271 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0431.g17271 ⟨trivial, trivial, trivial, trivial⟩

theorem a17272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0431.g17272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17273 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17273 ⟨trivial, a17272, trivial⟩

theorem a17274 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0431.g17274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17275 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0431.g17275 ⟨a17274, trivial, trivial, trivial, a17273, trivial⟩

theorem a17276 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0431.g17276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17277 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0431.g17277 ⟨trivial, trivial, trivial, trivial, trivial, a17276, trivial⟩

theorem a17278 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0431.g17278 ⟨a17277, trivial, a17275, trivial⟩

theorem a17279 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0431.g17279 ⟨trivial, a17278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
