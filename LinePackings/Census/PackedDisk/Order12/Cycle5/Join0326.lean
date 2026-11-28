module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1304
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1305
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1306
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1307
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0325

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52160 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1304.g52160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52161 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 47 Block1304.g52161 ⟨a52160, a52159, trivial, a52158, trivial, trivial, trivial, trivial, trivial⟩

theorem a52162 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1304.g52162 ⟨a52161, a52157, a52152, trivial, trivial, a52149, trivial⟩

theorem a52163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1304.g52163 ⟨a52162, a52145, a52124, trivial⟩

theorem a52164 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1304.g52164 ⟨trivial, trivial, trivial, trivial⟩

theorem a52165 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52165 ⟨trivial, a52164, trivial⟩

theorem a52166 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1304.g52166 ⟨a52165, a52163, trivial⟩

theorem a52167 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52167 ⟨trivial, trivial, trivial⟩

theorem a52168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52168 ⟨trivial, trivial, trivial⟩

theorem a52169 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52169 ⟨trivial, a52168, trivial⟩

theorem a52170 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52170 ⟨trivial, a52169, trivial⟩

theorem a52171 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1304.g52171 ⟨trivial, a52170, trivial, trivial, trivial⟩

theorem a52172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52172 ⟨trivial, trivial, trivial⟩

theorem a52173 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52173 ⟨trivial, a52172, trivial⟩

theorem a52174 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52174 ⟨trivial, a52173, trivial⟩

theorem a52175 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1304.g52175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52176 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1304.g52176 ⟨a52175, a52174, a52171, a52167, trivial⟩

theorem a52177 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1304.g52177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52178 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1304.g52178 ⟨trivial, trivial, trivial, trivial⟩

theorem a52179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52179 ⟨trivial, trivial, trivial⟩

theorem a52180 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52180 ⟨trivial, trivial, trivial⟩

theorem a52181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52181 ⟨trivial, a52180, trivial⟩

theorem a52182 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52182 ⟨trivial, a52181, trivial⟩

theorem a52183 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1304.g52183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52184 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1304.g52184 ⟨a52183, a52182, a52179, trivial⟩

theorem a52185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52185 ⟨trivial, trivial, trivial⟩

theorem a52186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1304.g52186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52187 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1304.g52187 ⟨a52186, a52185, trivial⟩

theorem a52188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1304.g52188 ⟨trivial, trivial, trivial⟩

theorem a52189 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52189 ⟨trivial, a52188, trivial⟩

theorem a52190 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1304.g52190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52191 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1304.g52191 ⟨a52190, a52189, a52187, trivial⟩

theorem a52192 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52192 ⟨trivial, a52191, trivial⟩

theorem a52193 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1304.g52193 ⟨trivial, trivial, trivial, trivial⟩

theorem a52194 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1304.g52194 ⟨trivial, trivial, trivial, a52193, trivial⟩

theorem a52195 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52195 ⟨trivial, a52194, trivial⟩

theorem a52196 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1304.g52196 ⟨trivial, a52195, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52197 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1304.g52197 ⟨a52196, a52192, trivial, a52184, trivial⟩

theorem a52198 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1304.g52198 ⟨trivial, a52197, trivial⟩

theorem a52199 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1304.g52199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52200 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1305.g52200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52201 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52201 ⟨trivial, a52200, trivial⟩

theorem a52202 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1305.g52202 ⟨trivial, a52201, trivial, trivial, trivial, trivial⟩

theorem a52203 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52203 ⟨trivial, a52202, trivial⟩

theorem a52204 : GoodAt (mkPar 12 5) tab12 [9, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1305.g52204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52205 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 254 Block1305.g52205 ⟨a52204, a52203, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a52199, trivial⟩

theorem a52206 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1305.g52206 ⟨a52205, a52198, a52178, a52177, trivial, trivial, a52176, trivial⟩

theorem a52207 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1305.g52207 ⟨a52206, a52166, a52110, a52103, trivial⟩

theorem a52208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1305.g52208 ⟨trivial, trivial, trivial⟩

theorem a52209 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52209 ⟨trivial, a52208, trivial⟩

theorem a52210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52210 ⟨trivial, a52209, trivial⟩

theorem a52211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52211 ⟨trivial, a52210, trivial⟩

theorem a52212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1305.g52212 ⟨trivial, a52211, trivial, trivial⟩

theorem a52213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1305.g52213 ⟨trivial, trivial, trivial, trivial⟩

theorem a52214 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52214 ⟨trivial, a52213, trivial⟩

theorem a52215 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1305.g52215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52216 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1305.g52216 ⟨a52215, a52214, trivial, a52212, trivial⟩

theorem a52217 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52217 ⟨trivial, a52216, trivial⟩

theorem a52218 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1305.g52218 ⟨a52217, a52207, trivial⟩

theorem a52219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1305.g52219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52220 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1305.g52220 ⟨trivial, trivial, trivial, a52219, trivial⟩

theorem a52221 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1305.g52221 ⟨a52220, trivial⟩

theorem a52222 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52222 ⟨trivial, a52221, trivial⟩

theorem a52223 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1305.g52223 ⟨trivial, a52222, trivial, trivial, trivial, trivial⟩

theorem a52224 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1305.g52224 ⟨a52223, trivial, trivial, trivial⟩

theorem a52225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52225 ⟨trivial, a52224, trivial⟩

theorem a52226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52226 ⟨trivial, a52225, trivial⟩

theorem a52227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52227 ⟨trivial, a52226, trivial⟩

theorem a52228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52228 ⟨trivial, a52227, trivial⟩

theorem a52229 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1305.g52229 ⟨trivial, trivial, trivial, trivial⟩

theorem a52230 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52230 ⟨trivial, a52229, trivial⟩

theorem a52231 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1305.g52231 ⟨trivial, a52230, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52232 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1305.g52232 ⟨a52231, a52228, trivial, trivial⟩

theorem a52233 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1305.g52233 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52234 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1305.g52234 ⟨trivial, trivial, trivial⟩

theorem a52235 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1305.g52235 ⟨trivial, trivial, a52234, trivial⟩

theorem a52236 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1305.g52236 ⟨trivial, trivial, trivial⟩

theorem a52237 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1305.g52237 ⟨trivial, trivial, trivial⟩

theorem a52238 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1305.g52238 ⟨trivial, a52237, trivial⟩

theorem a52239 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1305.g52239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52240 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1306.g52240 ⟨a52239, a52238, a52236, trivial⟩

theorem a52241 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52241 ⟨trivial, a52240, trivial⟩

theorem a52242 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1306.g52242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52243 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1306.g52243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52244 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52244 ⟨trivial, a52243, trivial⟩

theorem a52245 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block1306.g52245 ⟨trivial, a52244, trivial, trivial, trivial, trivial, trivial, trivial, a52242, trivial⟩

theorem a52246 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1306.g52246 ⟨a52245, a52241, a52235, a52233, a52232, trivial⟩

theorem a52247 : GoodAt (mkPar 12 5) tab12 [4, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1306.g52247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52248 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52248 ⟨trivial, trivial, trivial, trivial⟩

theorem a52249 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1306.g52249 ⟨trivial, trivial, a52248, trivial⟩

theorem a52250 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1306.g52250 ⟨trivial, trivial, a52249, trivial⟩

theorem a52251 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52251 ⟨trivial, trivial, trivial, trivial⟩

theorem a52252 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1306.g52252 ⟨trivial, trivial, a52251, trivial⟩

theorem a52253 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52253 ⟨trivial, trivial, trivial, trivial⟩

theorem a52254 : GoodAt (mkPar 12 5) tab12 [3, 5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52254 ⟨trivial, a52253, trivial⟩

theorem a52255 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 17 Block1306.g52255 ⟨trivial, a52254, a52252, a52250, trivial, trivial⟩

theorem a52256 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52256 ⟨trivial, trivial, trivial, trivial⟩

theorem a52257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52257 ⟨trivial, trivial, trivial, trivial⟩

theorem a52258 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52258 ⟨trivial, a52257, trivial⟩

theorem a52259 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1306.g52259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52260 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1306.g52260 ⟨a52259, a52258, trivial, a52256, trivial⟩

theorem a52261 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1306.g52261 ⟨trivial, trivial, a52260, trivial⟩

theorem a52262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1306.g52262 ⟨trivial, trivial, trivial⟩

theorem a52263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52263 ⟨trivial, a52262, trivial⟩

theorem a52264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52264 ⟨trivial, a52263, trivial⟩

theorem a52265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1306.g52265 ⟨trivial, trivial, a52264, trivial⟩

theorem a52266 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52266 ⟨trivial, trivial, trivial, trivial⟩

theorem a52267 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1306.g52267 ⟨a52266, trivial⟩

theorem a52268 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52268 ⟨trivial, a52267, trivial⟩

theorem a52269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1306.g52269 ⟨trivial, a52268, trivial, trivial, trivial, trivial⟩

theorem a52270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1306.g52270 ⟨a52269, trivial, trivial, trivial⟩

theorem a52271 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1306.g52271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1306.g52272 ⟨a52271, a52270, trivial⟩

theorem a52273 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52273 ⟨trivial, a52272, trivial⟩

theorem a52274 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1306.g52274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52275 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1306.g52275 ⟨a52274, a52273, trivial⟩

theorem a52276 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52276 ⟨trivial, a52275, trivial⟩

theorem a52277 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1306.g52277 ⟨trivial, trivial, trivial, trivial⟩

theorem a52278 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1306.g52278 ⟨trivial, a52277, trivial⟩

theorem a52279 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1306.g52279 ⟨trivial, a52278, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52280 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1307.g52280 ⟨a52279, a52276, a52265, trivial, trivial⟩

theorem a52281 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1307.g52281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1307.g52282 ⟨trivial, trivial, trivial, trivial⟩

theorem a52283 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1307.g52283 ⟨trivial, trivial, a52282, trivial⟩

theorem a52284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1307.g52284 ⟨trivial, trivial, trivial⟩

theorem a52285 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52285 ⟨trivial, a52284, trivial⟩

theorem a52286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1307.g52286 ⟨trivial, trivial, trivial⟩

theorem a52287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52287 ⟨trivial, a52286, trivial⟩

theorem a52288 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52288 ⟨trivial, a52287, trivial⟩

theorem a52289 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52289 ⟨trivial, a52288, trivial⟩

theorem a52290 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1307.g52290 ⟨trivial, a52289, trivial, trivial⟩

theorem a52291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1307.g52291 ⟨trivial, trivial, trivial⟩

theorem a52292 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52292 ⟨trivial, a52291, trivial⟩

theorem a52293 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1307.g52293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52294 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1307.g52294 ⟨a52293, a52292, trivial⟩

theorem a52295 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52295 ⟨trivial, a52294, trivial⟩

theorem a52296 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1307.g52296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52297 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1307.g52297 ⟨a52296, a52295, a52290, a52285, trivial⟩

theorem a52298 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52298 ⟨trivial, a52297, trivial⟩

theorem a52299 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1307.g52299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52300 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1307.g52300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52301 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52301 ⟨trivial, a52300, trivial⟩

theorem a52302 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1307.g52302 ⟨trivial, a52301, trivial, trivial, trivial, trivial, trivial, a52299, trivial⟩

theorem a52303 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1307.g52303 ⟨a52302, a52298, a52283, a52281, a52280, trivial⟩

theorem a52304 : GoodAt (mkPar 12 5) tab12 [0, 1, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1307.g52304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52305 : GoodAt (mkPar 12 5) tab12 [1, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52305 ⟨trivial, a52304, trivial⟩

theorem a52306 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1307.g52306 ⟨a52305, a52303, trivial⟩

theorem a52307 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1307.g52307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52308 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1307.g52308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52309 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52309 ⟨trivial, a52308, trivial⟩

theorem a52310 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1307.g52310 ⟨trivial, a52309, trivial, trivial, trivial, a52307, trivial⟩

theorem a52311 : GoodAt (mkPar 12 5) tab12 [4, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1307.g52311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52312 : GoodAt (mkPar 12 5) tab12 [6, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1307.g52312 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52313 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1307.g52313 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52314 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1307.g52314 ⟨trivial, trivial, a52313, trivial⟩

theorem a52315 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1307.g52315 ⟨trivial, trivial, trivial, trivial⟩

theorem a52316 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1307.g52316 ⟨trivial, a52315, trivial⟩

theorem a52317 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1307.g52317 ⟨trivial, a52316, trivial, trivial, trivial, trivial⟩

theorem a52318 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1307.g52318 ⟨trivial, trivial, trivial, trivial⟩

theorem a52319 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 9, 9, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 27 Block1307.g52319 ⟨trivial, trivial, a52318, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
