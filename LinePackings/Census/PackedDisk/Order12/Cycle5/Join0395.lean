module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1580
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1581
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1582
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1583
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0394

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63200 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1580.g63200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63201 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63201 ⟨trivial, a63200, trivial⟩

theorem a63202 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1580.g63202 ⟨trivial, a63201, trivial, trivial, trivial, trivial, a63199, trivial⟩

theorem a63203 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1580.g63203 ⟨a63202, trivial, trivial, a63198, trivial⟩

theorem a63204 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1580.g63204 ⟨a63203, a63196, trivial⟩

theorem a63205 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1580.g63205 ⟨trivial, trivial, trivial, trivial⟩

theorem a63206 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63206 ⟨trivial, a63205, trivial⟩

theorem a63207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1580.g63207 ⟨trivial, a63206, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63208 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1580.g63208 ⟨a63207, trivial, trivial⟩

theorem a63209 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1580.g63209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1580.g63210 ⟨a63209, trivial, trivial⟩

theorem a63211 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63211 ⟨trivial, a63210, trivial⟩

theorem a63212 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1580.g63212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1580.g63213 ⟨a63212, a63211, a63208, trivial⟩

theorem a63214 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1580.g63214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63215 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1580.g63215 ⟨a63214, trivial, trivial, trivial⟩

theorem a63216 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63216 ⟨trivial, a63215, trivial⟩

theorem a63217 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1580.g63217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63218 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1580.g63218 ⟨a63217, a63216, trivial, trivial⟩

theorem a63219 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1580.g63219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63220 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1580.g63220 ⟨a63219, a63218, trivial⟩

theorem a63221 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63221 ⟨trivial, a63220, trivial⟩

theorem a63222 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1580.g63222 ⟨trivial, trivial, trivial, trivial⟩

theorem a63223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1580.g63223 ⟨trivial, trivial, trivial, trivial⟩

theorem a63224 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63224 ⟨trivial, a63223, trivial⟩

theorem a63225 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1580.g63225 ⟨trivial, a63224, trivial, a63222, trivial⟩

theorem a63226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1580.g63226 ⟨trivial, trivial, trivial, trivial⟩

theorem a63227 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63227 ⟨trivial, a63226, trivial⟩

theorem a63228 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1580.g63228 ⟨trivial, a63227, trivial, trivial, trivial⟩

theorem a63229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1580.g63229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63230 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63230 ⟨trivial, a63229, trivial⟩

theorem a63231 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1580.g63231 ⟨trivial, a63230, a63228, trivial⟩

theorem a63232 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63232 ⟨trivial, a63231, trivial⟩

theorem a63233 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1580.g63233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63234 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1580.g63234 ⟨a63233, a63232, trivial, trivial, trivial, trivial, trivial, a63225, trivial⟩

theorem a63235 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1580.g63235 ⟨a63234, a63221, trivial, trivial, a63213, trivial⟩

theorem a63236 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1580.g63236 ⟨a63235, a63204, trivial⟩

theorem a63237 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1580.g63237 ⟨trivial, trivial, trivial⟩

theorem a63238 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1580.g63238 ⟨trivial, a63237, trivial⟩

theorem a63239 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1580.g63239 ⟨a63238, a63236, trivial⟩

theorem a63240 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63240 ⟨trivial, trivial, trivial, trivial⟩

theorem a63241 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63241 ⟨trivial, a63240, trivial⟩

theorem a63242 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1581.g63242 ⟨trivial, a63241, trivial, trivial, trivial, trivial⟩

theorem a63243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1581.g63243 ⟨a63242, trivial, trivial⟩

theorem a63244 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63244 ⟨trivial, a63243, trivial⟩

theorem a63245 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1581.g63245 ⟨trivial, trivial, trivial⟩

theorem a63246 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63246 ⟨trivial, a63245, trivial⟩

theorem a63247 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1581.g63247 ⟨trivial, a63246, trivial, trivial, trivial, trivial⟩

theorem a63248 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1581.g63248 ⟨a63247, a63244, trivial⟩

theorem a63249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63249 ⟨trivial, trivial, trivial, trivial⟩

theorem a63250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63250 ⟨trivial, a63249, trivial⟩

theorem a63251 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1581.g63251 ⟨a63250, trivial⟩

theorem a63252 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1581.g63252 ⟨trivial, trivial, trivial⟩

theorem a63253 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1581.g63253 ⟨a63252, trivial⟩

theorem a63254 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1581.g63254 ⟨trivial, a63253, a63251, trivial⟩

theorem a63255 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1581.g63255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63256 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1581.g63256 ⟨a63255, trivial, trivial, trivial⟩

theorem a63257 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1581.g63257 ⟨trivial, trivial, a63256, trivial⟩

theorem a63258 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63258 ⟨trivial, trivial, trivial, trivial⟩

theorem a63259 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63259 ⟨trivial, a63258, trivial⟩

theorem a63260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1581.g63260 ⟨trivial, a63259, trivial, trivial, trivial, trivial, trivial⟩

theorem a63261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1581.g63261 ⟨a63260, trivial, trivial⟩

theorem a63262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1581.g63262 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63263 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1581.g63263 ⟨a63262, a63261, trivial⟩

theorem a63264 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1581.g63264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63265 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1581.g63265 ⟨a63264, trivial, trivial⟩

theorem a63266 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1581.g63266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63267 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1581.g63267 ⟨a63266, a63265, trivial⟩

theorem a63268 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63268 ⟨trivial, a63267, trivial⟩

theorem a63269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63269 ⟨trivial, trivial, trivial, trivial⟩

theorem a63270 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63270 ⟨trivial, trivial, trivial, trivial⟩

theorem a63271 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1581.g63271 ⟨trivial, trivial, a63270, trivial⟩

theorem a63272 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63272 ⟨trivial, a63271, trivial⟩

theorem a63273 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1581.g63273 ⟨trivial, a63272, trivial, trivial, trivial, a63269, trivial⟩

theorem a63274 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1581.g63274 ⟨a63273, a63268, a63263, trivial⟩

theorem a63275 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1581.g63275 ⟨trivial, a63274, trivial⟩

theorem a63276 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1581.g63276 ⟨trivial, trivial, trivial, trivial⟩

theorem a63277 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1581.g63277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63278 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1581.g63278 ⟨a63277, trivial⟩

theorem a63279 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1581.g63279 ⟨trivial, trivial, trivial⟩

theorem a63280 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1582.g63280 ⟨trivial, a63279, trivial, trivial⟩

theorem a63281 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1582.g63281 ⟨trivial, trivial, trivial, trivial⟩

theorem a63282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1582.g63282 ⟨trivial, trivial, a63281, trivial⟩

theorem a63283 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63283 ⟨trivial, a63282, trivial⟩

theorem a63284 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1582.g63284 ⟨trivial, a63283, trivial, a63280, trivial⟩

theorem a63285 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1582.g63285 ⟨a63284, trivial⟩

theorem a63286 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 38 Block1582.g63286 ⟨trivial, a63285, a63278, trivial, trivial, a63276, trivial⟩

theorem a63287 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block1582.g63287 ⟨a63286, a63275, a63257, a63254, trivial, a63248, trivial⟩

theorem a63288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1582.g63288 ⟨a63287, a63239, a63182, trivial, trivial⟩

theorem a63289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1582.g63289 ⟨a63288, trivial, trivial⟩

theorem a63290 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1582.g63290 ⟨trivial, trivial, trivial, trivial⟩

theorem a63291 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1582.g63291 ⟨trivial, trivial, trivial, trivial⟩

theorem a63292 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1582.g63292 ⟨trivial, trivial, trivial⟩

theorem a63293 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63293 ⟨trivial, a63292, trivial⟩

theorem a63294 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1582.g63294 ⟨trivial, a63293, trivial, trivial⟩

theorem a63295 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1582.g63295 ⟨trivial, trivial, trivial, trivial⟩

theorem a63296 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63296 ⟨trivial, a63295, trivial⟩

theorem a63297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1582.g63297 ⟨trivial, a63296, trivial, trivial, trivial, trivial⟩

theorem a63298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1582.g63298 ⟨a63297, trivial, trivial⟩

theorem a63299 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63299 ⟨trivial, a63298, trivial⟩

theorem a63300 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1582.g63300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63301 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1582.g63301 ⟨a63300, a63299, trivial⟩

theorem a63302 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63302 ⟨trivial, a63301, trivial⟩

theorem a63303 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1582.g63303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63304 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1582.g63304 ⟨a63303, a63302, a63294, a63291, trivial, trivial, a63290, trivial⟩

theorem a63305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1582.g63305 ⟨a63304, trivial, trivial⟩

theorem a63306 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1582.g63306 ⟨trivial, trivial, trivial⟩

theorem a63307 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1582.g63307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a63306, trivial⟩

theorem a63308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1582.g63308 ⟨a63307, trivial, trivial, trivial, trivial⟩

theorem a63309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1582.g63309 ⟨a63308, trivial, trivial⟩

theorem a63310 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1582.g63310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63311 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1582.g63311 ⟨a63310, trivial, trivial, trivial, trivial⟩

theorem a63312 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1582.g63312 ⟨a63311, a63309, trivial⟩

theorem a63313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1582.g63313 ⟨trivial, trivial, trivial, trivial⟩

theorem a63314 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1582.g63314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63315 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1582.g63315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63314, trivial⟩

theorem a63316 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1582.g63316 ⟨a63315, trivial, trivial, trivial, a63313, trivial⟩

theorem a63317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1582.g63317 ⟨a63316, a63312, trivial⟩

theorem a63318 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1582.g63318 ⟨trivial, a63317, trivial⟩

theorem a63319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1582.g63319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63320 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1583.g63320 ⟨a63319, trivial, trivial⟩

theorem a63321 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63321 ⟨trivial, a63320, trivial⟩

theorem a63322 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1583.g63322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63323 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1583.g63323 ⟨a63322, trivial, a63321, trivial⟩

theorem a63324 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63324 ⟨trivial, a63323, trivial⟩

theorem a63325 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1583.g63325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63326 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1583.g63326 ⟨a63325, a63324, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63327 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1583.g63327 ⟨a63326, a63318, trivial, trivial⟩

theorem a63328 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63328 ⟨trivial, a63327, trivial⟩

theorem a63329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1583.g63329 ⟨trivial, trivial, trivial⟩

theorem a63330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63330 ⟨trivial, a63329, trivial⟩

theorem a63331 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63331 ⟨trivial, a63330, trivial⟩

theorem a63332 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1583.g63332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63333 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1583.g63333 ⟨a63332, a63331, trivial, trivial⟩

theorem a63334 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1583.g63334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63335 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1583.g63335 ⟨trivial, trivial, a63334, trivial⟩

theorem a63336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1583.g63336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1583.g63337 ⟨a63336, trivial, trivial⟩

theorem a63338 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63338 ⟨trivial, a63337, trivial⟩

theorem a63339 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1583.g63339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63340 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1583.g63340 ⟨a63339, trivial, a63338, trivial⟩

theorem a63341 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63341 ⟨trivial, a63340, trivial⟩

theorem a63342 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1583.g63342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63343 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1583.g63343 ⟨a63342, a63341, trivial, trivial, trivial⟩

theorem a63344 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63344 ⟨trivial, a63343, trivial⟩

theorem a63345 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1583.g63345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63346 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1583.g63346 ⟨trivial, a63345, trivial⟩

theorem a63347 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1583.g63347 ⟨trivial, a63346, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63348 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1583.g63348 ⟨a63347, a63344, a63335, trivial, trivial, a63333, trivial⟩

theorem a63349 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1583.g63349 ⟨a63348, a63328, trivial, trivial, a63305, trivial⟩

theorem a63350 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1583.g63350 ⟨a63349, a63289, trivial⟩

theorem a63351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1583.g63351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63352 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1583.g63352 ⟨a63351, trivial⟩

theorem a63353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1583.g63353 ⟨a63352, trivial, trivial, trivial⟩

theorem a63354 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1583.g63354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63355 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1583.g63355 ⟨a63354, trivial⟩

theorem a63356 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1583.g63356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63357 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1583.g63357 ⟨a63356, trivial⟩

theorem a63358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1583.g63358 ⟨a63357, a63355, trivial, trivial, trivial⟩

theorem a63359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1583.g63359 ⟨a63358, a63353, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
