module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2604
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2605
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2606
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2607
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0647
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0648
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0650

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a104160 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2604.g104160 ⟨a104159, a104156, a104140, a104136, trivial, a104129, trivial⟩

theorem a104161 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104161 ⟨trivial, a104160, trivial⟩

theorem a104162 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2604.g104162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104163 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2604.g104163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104164 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2604.g104164 ⟨a104163, trivial⟩

theorem a104165 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2604.g104165 ⟨a104164, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104166 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2604.g104166 ⟨a104165, trivial⟩

theorem a104167 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 510 Block2604.g104167 ⟨a104166, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a104162, trivial⟩

theorem a104168 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2604.g104168 ⟨a104167, a104161, a104118, a104116, trivial, trivial, trivial, trivial, a104115, trivial⟩

theorem a104169 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2604.g104169 ⟨a104168, a104072, a103692, a103670, a103665, a103664, trivial⟩

theorem a104170 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2604.g104170 ⟨a104169, trivial⟩

theorem a104171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104171 ⟨trivial, trivial, trivial⟩

theorem a104172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104172 ⟨trivial, a104171, trivial⟩

theorem a104173 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2604.g104173 ⟨trivial, trivial, a104172, trivial⟩

theorem a104174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104174 ⟨trivial, trivial, trivial⟩

theorem a104175 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104175 ⟨trivial, a104174, trivial⟩

theorem a104176 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104176 ⟨trivial, a104175, trivial⟩

theorem a104177 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2604.g104177 ⟨trivial, a104176, a104173, trivial⟩

theorem a104178 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104178 ⟨trivial, trivial, trivial⟩

theorem a104179 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104179 ⟨trivial, trivial, trivial⟩

theorem a104180 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2604.g104180 ⟨a104179, trivial⟩

theorem a104181 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2604.g104181 ⟨a104180, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2604.g104182 ⟨a104181, a104178, a104177, trivial, trivial, trivial⟩

theorem a104183 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2604.g104183 ⟨trivial, trivial, trivial, trivial⟩

theorem a104184 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2604.g104184 ⟨trivial, trivial, a104183, trivial, trivial⟩

theorem a104185 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104185 ⟨trivial, trivial, trivial⟩

theorem a104186 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104186 ⟨trivial, a104185, trivial⟩

theorem a104187 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2604.g104187 ⟨trivial, a104186, trivial⟩

theorem a104188 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2604.g104188 ⟨trivial, a104187, trivial, trivial⟩

theorem a104189 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2604.g104189 ⟨trivial, a104188, trivial, trivial, trivial⟩

theorem a104190 : GoodAt (mkPar 12 5) tab12 [2, 4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2604.g104190 ⟨trivial, trivial, trivial⟩

theorem a104191 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2604.g104191 ⟨a104190, trivial, a104189, trivial⟩

theorem a104192 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2604.g104192 ⟨trivial, trivial, trivial, trivial⟩

theorem a104193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2604.g104193 ⟨trivial, trivial, a104192, trivial, trivial⟩

theorem a104194 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2604.g104194 ⟨trivial, trivial, a104193, trivial⟩

theorem a104195 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2604.g104195 ⟨trivial, trivial, trivial, trivial⟩

theorem a104196 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2604.g104196 ⟨trivial, trivial, a104195, trivial⟩

theorem a104197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2604.g104197 ⟨trivial, a104196, trivial, trivial⟩

theorem a104198 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2604.g104198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104199 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2604.g104199 ⟨a104198, a104197, a104194, trivial⟩

theorem a104200 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2605.g104200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104201 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104201 ⟨trivial, trivial, trivial, trivial⟩

theorem a104202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104202 ⟨trivial, trivial, trivial, trivial⟩

theorem a104203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104203 ⟨trivial, trivial, trivial, trivial⟩

theorem a104204 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104204 ⟨trivial, a104203, trivial⟩

theorem a104205 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2605.g104205 ⟨trivial, a104204, a104202, trivial⟩

theorem a104206 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2605.g104206 ⟨trivial, trivial, a104205, trivial⟩

theorem a104207 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2605.g104207 ⟨trivial, trivial, trivial⟩

theorem a104208 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104208 ⟨trivial, a104207, trivial⟩

theorem a104209 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104209 ⟨trivial, a104208, trivial⟩

theorem a104210 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2605.g104210 ⟨trivial, a104209, a104206, a104201, trivial⟩

theorem a104211 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2605.g104211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104212 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2605.g104212 ⟨trivial, trivial, a104211, trivial⟩

theorem a104213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104213 ⟨trivial, trivial, trivial, trivial⟩

theorem a104214 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104214 ⟨trivial, trivial, trivial, trivial⟩

theorem a104215 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104215 ⟨trivial, a104214, trivial⟩

theorem a104216 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2605.g104216 ⟨trivial, a104215, a104213, trivial⟩

theorem a104217 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2605.g104217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104218 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2605.g104218 ⟨a104217, a104216, a104212, trivial⟩

theorem a104219 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104219 ⟨trivial, trivial, trivial, trivial⟩

theorem a104220 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2605.g104220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104221 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104221 ⟨trivial, a104220, trivial⟩

theorem a104222 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104222 ⟨trivial, a104221, trivial⟩

theorem a104223 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2605.g104223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104224 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2605.g104224 ⟨a104223, a104222, a104219, trivial, trivial, trivial⟩

theorem a104225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104225 ⟨trivial, trivial, trivial, trivial⟩

theorem a104226 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2605.g104226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104227 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2605.g104227 ⟨a104226, a104225, a104224, trivial⟩

theorem a104228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104228 ⟨trivial, trivial, trivial, trivial⟩

theorem a104229 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2605.g104229 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104230 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2605.g104230 ⟨trivial, trivial, a104229, trivial⟩

theorem a104231 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104231 ⟨trivial, a104230, trivial⟩

theorem a104232 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2605.g104232 ⟨trivial, a104231, a104228, trivial⟩

theorem a104233 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104233 ⟨trivial, trivial, trivial, trivial⟩

theorem a104234 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2605.g104234 ⟨trivial, trivial, trivial⟩

theorem a104235 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2605.g104235 ⟨trivial, a104234, trivial, trivial, trivial, a104233, trivial⟩

theorem a104236 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2605.g104236 ⟨a104235, a104232, a104227, trivial⟩

theorem a104237 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2605.g104237 ⟨trivial, a104236, trivial⟩

theorem a104238 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2605.g104238 ⟨trivial, a104237, a104218, trivial⟩

theorem a104239 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2605.g104239 ⟨trivial, trivial, trivial, trivial⟩

theorem a104240 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104240 ⟨trivial, trivial, trivial, trivial⟩

theorem a104241 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104241 ⟨a104240, trivial⟩

theorem a104242 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2606.g104242 ⟨a104241, trivial, trivial⟩

theorem a104243 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2606.g104243 ⟨trivial, trivial, trivial⟩

theorem a104244 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104244 ⟨a104243, trivial⟩

theorem a104245 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2606.g104245 ⟨a104244, a104242, trivial, trivial, trivial, trivial, trivial, a104239, trivial⟩

theorem a104246 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2606.g104246 ⟨a104245, a104238, a104210, a104200, a104199, trivial⟩

theorem a104247 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2606.g104247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104248 : GoodAt (mkPar 12 5) tab12 [1, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104248 ⟨a104247, trivial⟩

theorem a104249 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2606.g104249 ⟨a104248, a104246, trivial⟩

theorem a104250 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104250 ⟨trivial, trivial, trivial, trivial⟩

theorem a104251 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2606.g104251 ⟨a104250, trivial, trivial, trivial, trivial⟩

theorem a104252 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104252 ⟨trivial, trivial, trivial, trivial⟩

theorem a104253 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2606.g104253 ⟨trivial, trivial, trivial⟩

theorem a104254 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104254 ⟨a104253, trivial⟩

theorem a104255 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2606.g104255 ⟨a104254, a104252, trivial, trivial, trivial, trivial⟩

theorem a104256 : GoodAt (mkPar 12 5) tab12 [8, 6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104256 ⟨a104255, trivial⟩

theorem a104257 : GoodAt (mkPar 12 5) tab12 [6, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2606.g104257 ⟨a104256, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a104251, trivial⟩

theorem a104258 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2606.g104258 ⟨a104257, a104249, a104191, a104184, trivial, trivial, a104182, trivial⟩

theorem a104259 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2606.g104259 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104260 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2606.g104260 ⟨trivial, trivial, a104259, trivial⟩

theorem a104261 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2606.g104261 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104262 : GoodAt (mkPar 12 5) tab12 [2, 4, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2606.g104262 ⟨trivial, a104261, trivial⟩

theorem a104263 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2606.g104263 ⟨trivial, a104262, a104260, trivial, trivial⟩

theorem a104264 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104264 ⟨trivial, trivial, trivial, trivial⟩

theorem a104265 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2606.g104265 ⟨trivial, a104264, trivial, trivial, trivial⟩

theorem a104266 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2606.g104266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104267 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2606.g104267 ⟨trivial, a104266, trivial⟩

theorem a104268 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2606.g104268 ⟨trivial, a104267, trivial, trivial⟩

theorem a104269 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2606.g104269 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104270 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2606.g104270 ⟨a104269, trivial⟩

theorem a104271 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2606.g104271 ⟨trivial, a104270, a104268, trivial, trivial, a104265, trivial⟩

theorem a104272 : GoodAt (mkPar 12 5) tab12 [2, 5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2606.g104272 ⟨trivial, trivial, trivial⟩

theorem a104273 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2606.g104273 ⟨a104272, trivial, a104271, trivial⟩

theorem a104274 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104274 ⟨trivial, trivial, trivial, trivial⟩

theorem a104275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2606.g104275 ⟨trivial, trivial, a104274, trivial⟩

theorem a104276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2606.g104276 ⟨trivial, a104275, trivial⟩

theorem a104277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2606.g104277 ⟨trivial, a104276, trivial, trivial⟩

theorem a104278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2606.g104278 ⟨trivial, trivial, trivial, trivial⟩

theorem a104279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2606.g104279 ⟨trivial, trivial, trivial⟩

theorem a104280 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2607.g104280 ⟨trivial, a104279, a104278, trivial⟩

theorem a104281 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2607.g104281 ⟨trivial, trivial, a104280, trivial⟩

theorem a104282 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2607.g104282 ⟨trivial, trivial, a104281, trivial, trivial⟩

theorem a104283 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104283 ⟨trivial, trivial, trivial, trivial⟩

theorem a104284 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104284 ⟨trivial, trivial, trivial, trivial⟩

theorem a104285 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104285 ⟨trivial, a104284, trivial⟩

theorem a104286 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2607.g104286 ⟨trivial, a104285, trivial, trivial⟩

theorem a104287 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2607.g104287 ⟨trivial, a104286, a104283, trivial⟩

theorem a104288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2607.g104288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104289 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104289 ⟨trivial, trivial, trivial, trivial⟩

theorem a104290 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2607.g104290 ⟨trivial, a104289, trivial, trivial⟩

theorem a104291 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2607.g104291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2607.g104292 ⟨a104291, a104290, a104288, trivial⟩

theorem a104293 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2607.g104293 ⟨trivial, trivial, trivial⟩

theorem a104294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2607.g104294 ⟨trivial, a104293, trivial, trivial⟩

theorem a104295 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2607.g104295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104296 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2607.g104296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a104297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104297 ⟨trivial, a104296, trivial⟩

theorem a104298 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104298 ⟨trivial, a104297, trivial⟩

theorem a104299 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2607.g104299 ⟨trivial, a104298, a104295, trivial⟩

theorem a104300 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104300 ⟨trivial, a104299, trivial⟩

theorem a104301 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2607.g104301 ⟨trivial, a104300, a104294, trivial⟩

theorem a104302 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104302 ⟨trivial, trivial, trivial, trivial⟩

theorem a104303 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2607.g104303 ⟨trivial, trivial, trivial⟩

theorem a104304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2607.g104304 ⟨trivial, a104303, trivial, trivial, trivial, a104302, trivial⟩

theorem a104305 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2607.g104305 ⟨a104304, a104301, a104292, trivial⟩

theorem a104306 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104306 ⟨trivial, a104305, trivial⟩

theorem a104307 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2607.g104307 ⟨trivial, a104306, a104287, trivial⟩

theorem a104308 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104308 ⟨trivial, trivial, trivial, trivial⟩

theorem a104309 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2607.g104309 ⟨a104308, trivial⟩

theorem a104310 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2607.g104310 ⟨a104309, trivial, trivial⟩

theorem a104311 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2607.g104311 ⟨trivial, trivial, trivial⟩

theorem a104312 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2607.g104312 ⟨a104311, trivial⟩

theorem a104313 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block2607.g104313 ⟨a104312, a104310, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104314 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2607.g104314 ⟨a104313, a104307, a104282, trivial, a104277, trivial⟩

theorem a104315 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104315 ⟨trivial, trivial, trivial, trivial⟩

theorem a104316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2607.g104316 ⟨trivial, trivial, trivial, trivial⟩

theorem a104317 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2607.g104317 ⟨trivial, a104316, trivial⟩

theorem a104318 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2607.g104318 ⟨trivial, a104317, trivial, a104315, trivial⟩

theorem a104319 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2607.g104319 ⟨trivial, trivial, a104318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
