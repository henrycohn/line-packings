module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1128
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1129
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1130
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1131
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0281

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45120 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45120 ⟨trivial, a45119, trivial⟩

theorem a45121 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1128.g45121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45122 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block1128.g45122 ⟨a45121, a45120, a45118, trivial, trivial, trivial, trivial, trivial⟩

theorem a45123 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1128.g45123 ⟨a45122, trivial, trivial, trivial⟩

theorem a45124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1128.g45124 ⟨a45123, trivial, trivial⟩

theorem a45125 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1128.g45125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1128.g45126 ⟨a45125, trivial, trivial, trivial, trivial⟩

theorem a45127 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1128.g45127 ⟨a45126, a45124, trivial⟩

theorem a45128 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1128.g45128 ⟨trivial, trivial, trivial, trivial⟩

theorem a45129 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1128.g45129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45130 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1128.g45130 ⟨a45129, trivial, trivial, trivial, a45128, trivial⟩

theorem a45131 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1128.g45131 ⟨a45130, a45127, trivial⟩

theorem a45132 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45132 ⟨trivial, a45131, trivial⟩

theorem a45133 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1128.g45133 ⟨trivial, trivial, trivial⟩

theorem a45134 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1128.g45134 ⟨trivial, trivial, a45133, trivial⟩

theorem a45135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1128.g45135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45136 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1128.g45136 ⟨a45135, trivial, trivial⟩

theorem a45137 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45137 ⟨trivial, a45136, trivial⟩

theorem a45138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1128.g45138 ⟨trivial, trivial, trivial⟩

theorem a45139 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45139 ⟨trivial, a45138, trivial⟩

theorem a45140 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1128.g45140 ⟨trivial, trivial, trivial, trivial⟩

theorem a45141 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45141 ⟨trivial, a45140, trivial⟩

theorem a45142 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1128.g45142 ⟨trivial, a45141, trivial, trivial, trivial, trivial, trivial⟩

theorem a45143 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1128.g45143 ⟨a45142, a45139, a45137, trivial⟩

theorem a45144 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45144 ⟨trivial, a45143, trivial⟩

theorem a45145 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1128.g45145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45146 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45146 ⟨trivial, a45145, trivial⟩

theorem a45147 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1128.g45147 ⟨trivial, a45146, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45148 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1128.g45148 ⟨a45147, a45144, trivial, trivial, trivial, a45134, trivial⟩

theorem a45149 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1128.g45149 ⟨a45148, a45132, a45111, trivial⟩

theorem a45150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1128.g45150 ⟨trivial, trivial, trivial⟩

theorem a45151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1128.g45151 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45152 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1128.g45152 ⟨a45151, a45150, trivial⟩

theorem a45153 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1128.g45153 ⟨trivial, trivial, trivial, trivial⟩

theorem a45154 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45154 ⟨trivial, a45153, trivial⟩

theorem a45155 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1128.g45155 ⟨trivial, a45154, trivial, trivial, trivial, trivial⟩

theorem a45156 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1128.g45156 ⟨a45155, a45152, trivial⟩

theorem a45157 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1128.g45157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45158 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1128.g45158 ⟨a45157, trivial, trivial⟩

theorem a45159 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1128.g45159 ⟨trivial, a45158, trivial⟩

theorem a45160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1129.g45160 ⟨trivial, a45159, trivial, trivial, trivial⟩

theorem a45161 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1129.g45161 ⟨a45160, trivial, trivial⟩

theorem a45162 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45162 ⟨trivial, trivial, trivial, trivial⟩

theorem a45163 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45163 ⟨trivial, a45162, trivial⟩

theorem a45164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1129.g45164 ⟨trivial, a45163, trivial, trivial, trivial, trivial⟩

theorem a45165 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1129.g45165 ⟨a45164, a45161, trivial⟩

theorem a45166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45166 ⟨trivial, trivial, trivial, trivial⟩

theorem a45167 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45167 ⟨trivial, trivial, trivial, trivial⟩

theorem a45168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45168 ⟨trivial, trivial, trivial, trivial⟩

theorem a45169 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45169 ⟨trivial, a45168, trivial⟩

theorem a45170 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1129.g45170 ⟨trivial, a45169, a45167, trivial⟩

theorem a45171 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45171 ⟨trivial, a45170, trivial⟩

theorem a45172 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1129.g45172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45173 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1129.g45173 ⟨a45172, a45171, trivial, trivial, a45166, trivial⟩

theorem a45174 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1129.g45174 ⟨a45173, a45165, trivial⟩

theorem a45175 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45175 ⟨trivial, a45174, trivial⟩

theorem a45176 : GoodAt (mkPar 12 5) tab12 [3, 3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1129.g45176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45177 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1129.g45177 ⟨a45176, a45175, trivial, a45156, trivial⟩

theorem a45178 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45178 ⟨trivial, trivial, trivial, trivial⟩

theorem a45179 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1129.g45179 ⟨a45178, trivial⟩

theorem a45180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1129.g45180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45181 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1129.g45181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45182 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45182 ⟨trivial, a45181, trivial⟩

theorem a45183 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1129.g45183 ⟨trivial, a45182, trivial, a45180, trivial⟩

theorem a45184 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1129.g45184 ⟨trivial, trivial, a45183, trivial⟩

theorem a45185 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1129.g45185 ⟨a45184, trivial⟩

theorem a45186 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1129.g45186 ⟨trivial, a45185, a45179, trivial, trivial, trivial⟩

theorem a45187 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1129.g45187 ⟨a45186, trivial, trivial, trivial⟩

theorem a45188 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1129.g45188 ⟨a45187, trivial⟩

theorem a45189 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1129.g45189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45190 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1129.g45190 ⟨trivial, trivial, a45189, trivial⟩

theorem a45191 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45191 ⟨trivial, a45190, trivial⟩

theorem a45192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1129.g45192 ⟨trivial, a45191, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45193 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1129.g45193 ⟨a45192, trivial, trivial⟩

theorem a45194 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45194 ⟨trivial, a45193, trivial⟩

theorem a45195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1129.g45195 ⟨trivial, trivial, trivial, trivial⟩

theorem a45196 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45196 ⟨trivial, a45195, trivial⟩

theorem a45197 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1129.g45197 ⟨trivial, a45196, trivial, trivial⟩

theorem a45198 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1129.g45198 ⟨trivial, a45197, trivial⟩

theorem a45199 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1129.g45199 ⟨trivial, a45198, trivial, trivial, trivial, trivial, trivial⟩

theorem a45200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1130.g45200 ⟨a45199, a45194, trivial, trivial⟩

theorem a45201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1130.g45201 ⟨a45200, a45188, trivial⟩

theorem a45202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1130.g45202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1130.g45203 ⟨a45202, trivial, trivial⟩

theorem a45204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45204 ⟨trivial, a45203, trivial⟩

theorem a45205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1130.g45205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1130.g45206 ⟨a45205, trivial, trivial⟩

theorem a45207 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45207 ⟨trivial, a45206, trivial⟩

theorem a45208 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1130.g45208 ⟨trivial, a45207, trivial, trivial⟩

theorem a45209 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45209 ⟨trivial, a45208, trivial⟩

theorem a45210 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1130.g45210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45211 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45211 ⟨trivial, a45210, trivial⟩

theorem a45212 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1130.g45212 ⟨trivial, a45211, trivial, trivial, trivial, trivial, trivial⟩

theorem a45213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1130.g45213 ⟨a45212, a45209, trivial, trivial, a45204, trivial⟩

theorem a45214 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1130.g45214 ⟨a45213, a45201, trivial⟩

theorem a45215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1130.g45215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45216 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45216 ⟨trivial, a45215, trivial⟩

theorem a45217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1130.g45217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45218 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1130.g45218 ⟨trivial, trivial, trivial, trivial⟩

theorem a45219 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1130.g45219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a45218, trivial⟩

theorem a45220 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1130.g45220 ⟨a45219, a45217, a45216, trivial⟩

theorem a45221 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45221 ⟨trivial, a45220, trivial⟩

theorem a45222 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45222 ⟨trivial, a45221, trivial⟩

theorem a45223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1130.g45223 ⟨trivial, trivial, trivial, trivial⟩

theorem a45224 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45224 ⟨trivial, a45223, trivial⟩

theorem a45225 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1130.g45225 ⟨trivial, a45224, trivial, trivial, trivial⟩

theorem a45226 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1130.g45226 ⟨a45225, trivial⟩

theorem a45227 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45227 ⟨trivial, a45226, trivial⟩

theorem a45228 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1130.g45228 ⟨trivial, trivial, trivial, trivial⟩

theorem a45229 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45229 ⟨trivial, a45228, trivial⟩

theorem a45230 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1130.g45230 ⟨trivial, a45229, a45227, trivial, trivial, trivial, trivial, trivial⟩

theorem a45231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1130.g45231 ⟨a45230, a45222, trivial, trivial, trivial⟩

theorem a45232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1130.g45232 ⟨a45231, trivial, trivial⟩

theorem a45233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1130.g45233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1130.g45234 ⟨a45233, trivial, trivial⟩

theorem a45235 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1130.g45235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45236 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1130.g45236 ⟨a45235, trivial, trivial⟩

theorem a45237 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45237 ⟨trivial, a45236, trivial⟩

theorem a45238 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1130.g45238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45239 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1130.g45239 ⟨trivial, a45238, trivial⟩

theorem a45240 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45240 ⟨trivial, a45239, trivial⟩

theorem a45241 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1131.g45241 ⟨trivial, trivial, a45240, trivial, trivial, trivial, trivial, trivial⟩

theorem a45242 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1131.g45242 ⟨a45241, a45237, trivial, trivial, a45234, trivial⟩

theorem a45243 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1131.g45243 ⟨a45242, a45232, trivial⟩

theorem a45244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45244 ⟨trivial, trivial, trivial, trivial⟩

theorem a45245 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45245 ⟨trivial, trivial, trivial, trivial⟩

theorem a45246 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45246 ⟨trivial, a45245, trivial⟩

theorem a45247 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45247 ⟨trivial, trivial, trivial, trivial⟩

theorem a45248 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45248 ⟨trivial, a45247, trivial⟩

theorem a45249 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45249 ⟨trivial, a45248, trivial⟩

theorem a45250 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1131.g45250 ⟨trivial, trivial, a45249, trivial, trivial, trivial, trivial, trivial⟩

theorem a45251 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1131.g45251 ⟨a45250, a45246, trivial, trivial, a45244, trivial⟩

theorem a45252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1131.g45252 ⟨a45251, a45243, trivial⟩

theorem a45253 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1131.g45253 ⟨trivial, trivial, trivial⟩

theorem a45254 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1131.g45254 ⟨a45253, a45252, trivial⟩

theorem a45255 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45255 ⟨trivial, trivial, trivial, trivial⟩

theorem a45256 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1131.g45256 ⟨trivial, a45255, trivial, trivial, trivial⟩

theorem a45257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1131.g45257 ⟨a45256, trivial, trivial⟩

theorem a45258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1131.g45258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45259 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1131.g45259 ⟨a45258, a45257, trivial⟩

theorem a45260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1131.g45260 ⟨trivial, trivial, trivial⟩

theorem a45261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45261 ⟨trivial, a45260, trivial⟩

theorem a45262 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1131.g45262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45263 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1131.g45263 ⟨a45262, a45261, a45259, trivial⟩

theorem a45264 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45264 ⟨trivial, trivial, trivial, trivial⟩

theorem a45265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1131.g45265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1131.g45266 ⟨a45265, trivial, trivial⟩

theorem a45267 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1131.g45267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1131.g45268 ⟨a45267, trivial, trivial⟩

theorem a45269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45269 ⟨trivial, a45268, trivial⟩

theorem a45270 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1131.g45270 ⟨trivial, trivial, trivial, trivial⟩

theorem a45271 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45271 ⟨trivial, a45270, trivial⟩

theorem a45272 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1131.g45272 ⟨trivial, a45271, trivial, trivial, trivial, trivial, trivial⟩

theorem a45273 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1131.g45273 ⟨a45272, a45269, a45266, trivial⟩

theorem a45274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1131.g45274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45275 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1131.g45275 ⟨a45274, trivial, trivial⟩

theorem a45276 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1131.g45276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1131.g45277 ⟨a45276, trivial, trivial⟩

theorem a45278 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1131.g45278 ⟨trivial, a45277, trivial⟩

theorem a45279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1131.g45279 ⟨trivial, a45278, a45275, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
