module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2028
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2029
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2030
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2031
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0499
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0501
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0504
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0505
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0506

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81120 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81120 ⟨trivial, a81119, trivial⟩

theorem a81121 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 39 Block2028.g81121 ⟨trivial, a81120, a81117, trivial, trivial, trivial, trivial⟩

theorem a81122 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81122 ⟨trivial, a81121, trivial⟩

theorem a81123 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2028.g81123 ⟨trivial, a81122, trivial, trivial, a81114, trivial⟩

theorem a81124 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81124 ⟨trivial, a81123, trivial⟩

theorem a81125 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2028.g81125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81126 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2028.g81126 ⟨a81125, trivial⟩

theorem a81127 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2028.g81127 ⟨a81126, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81128 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2028.g81128 ⟨a81127, a81124, trivial, trivial, trivial, trivial, trivial, a81110, trivial⟩

theorem a81129 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2028.g81129 ⟨a81128, a81104, a81044, trivial, trivial, trivial, trivial, a81036, trivial⟩

theorem a81130 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2028.g81130 ⟨a81129, a81018, a80831, trivial, trivial, trivial, a80814, trivial⟩

theorem a81131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2028.g81131 ⟨a81130, a80701, a80245, trivial, a80241, trivial⟩

theorem a81132 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2028.g81132 ⟨a81131, a79925, trivial⟩

theorem a81133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2028.g81133 ⟨trivial, trivial, trivial, trivial⟩

theorem a81134 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81134 ⟨trivial, a81133, trivial⟩

theorem a81135 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2028.g81135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81136 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2028.g81136 ⟨a81135, a81134, trivial, trivial⟩

theorem a81137 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2028.g81137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81138 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2028.g81138 ⟨a81137, a81136, trivial⟩

theorem a81139 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2028.g81139 ⟨a81138, trivial⟩

theorem a81140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2028.g81140 ⟨trivial, a81139, trivial, trivial⟩

theorem a81141 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2028.g81141 ⟨a81140, trivial, trivial⟩

theorem a81142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2028.g81142 ⟨a81141, trivial⟩

theorem a81143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2028.g81143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81144 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2028.g81144 ⟨a81143, trivial, trivial⟩

theorem a81145 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81145 ⟨trivial, a81144, trivial⟩

theorem a81146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2028.g81146 ⟨trivial, trivial, trivial, trivial⟩

theorem a81147 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2028.g81147 ⟨trivial, trivial, trivial, trivial⟩

theorem a81148 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81148 ⟨trivial, a81147, trivial⟩

theorem a81149 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81149 ⟨trivial, a81148, trivial⟩

theorem a81150 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2028.g81150 ⟨trivial, trivial, trivial⟩

theorem a81151 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2028.g81151 ⟨trivial, a81150, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2028.g81152 ⟨a81151, a81149, trivial, trivial, trivial, a81146, trivial⟩

theorem a81153 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2028.g81153 ⟨a81152, a81145, trivial⟩

theorem a81154 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81154 ⟨trivial, a81153, trivial⟩

theorem a81155 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2028.g81155 ⟨trivial, trivial, trivial⟩

theorem a81156 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2028.g81156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81157 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2028.g81157 ⟨a81156, trivial, trivial⟩

theorem a81158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81158 ⟨trivial, a81157, trivial⟩

theorem a81159 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2028.g81159 ⟨trivial, a81158, trivial⟩

theorem a81160 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2029.g81160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81161 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2029.g81161 ⟨a81160, a81159, trivial, trivial⟩

theorem a81162 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81162 ⟨trivial, a81161, trivial⟩

theorem a81163 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2029.g81163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81164 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2029.g81164 ⟨a81163, trivial⟩

theorem a81165 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2029.g81165 ⟨trivial, a81164, trivial, trivial, trivial, trivial⟩

theorem a81166 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2029.g81166 ⟨a81165, a81162, trivial, trivial, a81155, trivial⟩

theorem a81167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2029.g81167 ⟨a81166, a81154, trivial, trivial⟩

theorem a81168 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2029.g81168 ⟨a81167, a81142, trivial⟩

theorem a81169 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2029.g81169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2029.g81170 ⟨a81169, trivial, trivial⟩

theorem a81171 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2029.g81171 ⟨trivial, trivial, trivial, trivial⟩

theorem a81172 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2029.g81172 ⟨trivial, trivial, trivial, trivial⟩

theorem a81173 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81173 ⟨trivial, a81172, trivial⟩

theorem a81174 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2029.g81174 ⟨trivial, a81173, trivial, trivial, trivial⟩

theorem a81175 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81175 ⟨trivial, a81174, trivial⟩

theorem a81176 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2029.g81176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81177 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2029.g81177 ⟨a81176, a81175, trivial, trivial, a81171, trivial⟩

theorem a81178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2029.g81178 ⟨a81177, trivial, trivial, a81170, trivial⟩

theorem a81179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2029.g81179 ⟨a81178, a81168, trivial⟩

theorem a81180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2029.g81180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2029.g81181 ⟨a81180, trivial, trivial, trivial⟩

theorem a81182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2029.g81182 ⟨a81181, trivial, trivial⟩

theorem a81183 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2029.g81183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81184 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2029.g81184 ⟨a81183, trivial, trivial⟩

theorem a81185 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2029.g81185 ⟨trivial, trivial, trivial⟩

theorem a81186 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81186 ⟨trivial, a81185, trivial⟩

theorem a81187 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2029.g81187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2029.g81188 ⟨a81187, a81186, trivial, trivial, trivial, a81184, trivial⟩

theorem a81189 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2029.g81189 ⟨a81188, a81182, trivial⟩

theorem a81190 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2029.g81190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2029.g81191 ⟨a81190, trivial, trivial⟩

theorem a81192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81192 ⟨trivial, a81191, trivial⟩

theorem a81193 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2029.g81193 ⟨trivial, trivial, trivial, trivial⟩

theorem a81194 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2029.g81194 ⟨trivial, trivial, trivial, trivial⟩

theorem a81195 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2029.g81195 ⟨trivial, a81194, trivial⟩

theorem a81196 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2029.g81196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81197 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2029.g81197 ⟨a81196, a81195, trivial, trivial, trivial, a81193, trivial⟩

theorem a81198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2029.g81198 ⟨a81197, a81192, a81189, trivial⟩

theorem a81199 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2029.g81199 ⟨trivial, trivial, trivial⟩

theorem a81200 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81200 ⟨trivial, a81199, trivial⟩

theorem a81201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2030.g81201 ⟨trivial, a81200, trivial, trivial, trivial⟩

theorem a81202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2030.g81202 ⟨a81201, trivial, trivial⟩

theorem a81203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2030.g81203 ⟨trivial, trivial, trivial⟩

theorem a81204 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81204 ⟨trivial, a81203, trivial⟩

theorem a81205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2030.g81205 ⟨trivial, trivial, trivial, trivial⟩

theorem a81206 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2030.g81206 ⟨trivial, trivial, trivial⟩

theorem a81207 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81207 ⟨trivial, a81206, trivial⟩

theorem a81208 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2030.g81208 ⟨trivial, trivial, trivial⟩

theorem a81209 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81209 ⟨trivial, a81208, trivial⟩

theorem a81210 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2030.g81210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81211 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2030.g81211 ⟨a81210, a81209, a81207, trivial, trivial, a81205, trivial⟩

theorem a81212 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2030.g81212 ⟨a81211, a81204, trivial⟩

theorem a81213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81213 ⟨trivial, a81212, trivial⟩

theorem a81214 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2030.g81214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2030.g81215 ⟨a81214, trivial, trivial⟩

theorem a81216 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2030.g81216 ⟨trivial, trivial, trivial, trivial⟩

theorem a81217 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81217 ⟨trivial, a81216, trivial⟩

theorem a81218 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2030.g81218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81219 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2030.g81219 ⟨a81218, a81217, trivial, trivial, trivial, a81215, trivial⟩

theorem a81220 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2030.g81220 ⟨a81219, a81213, a81202, trivial⟩

theorem a81221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2030.g81221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81222 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2030.g81222 ⟨trivial, trivial, trivial, trivial⟩

theorem a81223 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81223 ⟨trivial, a81222, trivial⟩

theorem a81224 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2030.g81224 ⟨trivial, a81223, trivial, trivial, trivial⟩

theorem a81225 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81225 ⟨trivial, a81224, trivial⟩

theorem a81226 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2030.g81226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81227 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2030.g81227 ⟨a81226, a81225, trivial, trivial, a81221, trivial⟩

theorem a81228 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2030.g81228 ⟨a81227, a81220, trivial⟩

theorem a81229 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2030.g81229 ⟨trivial, trivial, trivial⟩

theorem a81230 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81230 ⟨trivial, a81229, trivial⟩

theorem a81231 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2030.g81231 ⟨a81230, a81228, trivial⟩

theorem a81232 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2030.g81232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81233 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2030.g81233 ⟨a81232, trivial, trivial⟩

theorem a81234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81234 ⟨trivial, a81233, trivial⟩

theorem a81235 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2030.g81235 ⟨trivial, a81234, trivial, trivial⟩

theorem a81236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2030.g81236 ⟨trivial, trivial, trivial, trivial⟩

theorem a81237 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2030.g81237 ⟨trivial, a81236, trivial⟩

theorem a81238 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2030.g81238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81239 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2030.g81239 ⟨a81238, a81237, trivial, a81235, trivial⟩

theorem a81240 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2031.g81240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81241 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2031.g81241 ⟨a81240, trivial, trivial⟩

theorem a81242 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81242 ⟨trivial, a81241, trivial⟩

theorem a81243 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2031.g81243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81244 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2031.g81244 ⟨a81243, a81242, trivial, trivial, trivial⟩

theorem a81245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2031.g81245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81246 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81246 ⟨trivial, a81245, trivial⟩

theorem a81247 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2031.g81247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81248 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2031.g81248 ⟨a81247, a81246, a81244, trivial⟩

theorem a81249 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81249 ⟨trivial, a81248, trivial⟩

theorem a81250 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2031.g81250 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81251 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2031.g81251 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81252 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2031.g81252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81253 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81253 ⟨trivial, a81252, trivial⟩

theorem a81254 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2031.g81254 ⟨trivial, a81253, trivial, a81251, trivial⟩

theorem a81255 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81255 ⟨trivial, a81254, trivial⟩

theorem a81256 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2031.g81256 ⟨trivial, a81255, trivial, trivial, trivial, trivial, trivial, a81250, trivial⟩

theorem a81257 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2031.g81257 ⟨a81256, a81249, trivial, trivial, trivial, trivial, a81239, trivial⟩

theorem a81258 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2031.g81258 ⟨a81257, a81231, trivial, trivial, a81198, trivial⟩

theorem a81259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2031.g81259 ⟨a81258, a81179, trivial⟩

theorem a81260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2031.g81260 ⟨trivial, trivial, trivial⟩

theorem a81261 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81261 ⟨trivial, a81260, trivial⟩

theorem a81262 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2031.g81262 ⟨trivial, trivial, trivial⟩

theorem a81263 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81263 ⟨trivial, a81262, trivial⟩

theorem a81264 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2031.g81264 ⟨trivial, a81263, trivial, trivial, trivial, trivial⟩

theorem a81265 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2031.g81265 ⟨a81264, a81261, trivial⟩

theorem a81266 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2031.g81266 ⟨a81265, trivial⟩

theorem a81267 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2031.g81267 ⟨a81266, a81259, trivial⟩

theorem a81268 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2031.g81268 ⟨a81267, a81132, trivial⟩

theorem a81269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2031.g81269 ⟨trivial, trivial, trivial, trivial⟩

theorem a81270 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2031.g81270 ⟨trivial, a81269, trivial⟩

theorem a81271 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2031.g81271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81272 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2031.g81272 ⟨a81271, a81270, trivial, trivial⟩

theorem a81273 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2031.g81273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81274 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2031.g81274 ⟨a81273, a81272, trivial⟩

theorem a81275 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2031.g81275 ⟨a81274, trivial⟩

theorem a81276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2031.g81276 ⟨trivial, a81275, trivial, trivial⟩

theorem a81277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2031.g81277 ⟨a81276, trivial, trivial⟩

theorem a81278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2031.g81278 ⟨a81277, trivial⟩

theorem a81279 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2031.g81279 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
