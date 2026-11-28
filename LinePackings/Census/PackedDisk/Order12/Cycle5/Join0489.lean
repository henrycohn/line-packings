module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1956
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1957
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1958
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1959
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0488

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78240 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1956.g78240 ⟨trivial, a78239, trivial, a78237, trivial⟩

theorem a78241 : GoodAt (mkPar 12 5) tab12 [1, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78241 ⟨trivial, a78240, trivial⟩

theorem a78242 : GoodAt (mkPar 12 5) tab12 [2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1956.g78242 ⟨trivial, a78241, a78236, trivial⟩

theorem a78243 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1956.g78243 ⟨a78242, a78231, a78224, trivial⟩

theorem a78244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1956.g78244 ⟨trivial, trivial, trivial⟩

theorem a78245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78245 ⟨a78244, trivial⟩

theorem a78246 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1956.g78246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78247 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78247 ⟨trivial, a78246, trivial⟩

theorem a78248 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1956.g78248 ⟨trivial, a78247, trivial, trivial, trivial⟩

theorem a78249 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78249 ⟨trivial, a78248, trivial⟩

theorem a78250 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78250 ⟨a78249, trivial⟩

theorem a78251 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1956.g78251 ⟨trivial, a78250, a78245, trivial, trivial⟩

theorem a78252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78252 ⟨a78251, trivial⟩

theorem a78253 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78253 ⟨a78252, trivial⟩

theorem a78254 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1956.g78254 ⟨trivial, trivial, trivial⟩

theorem a78255 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1956.g78255 ⟨trivial, trivial, a78254, trivial⟩

theorem a78256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1956.g78256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1956.g78257 ⟨a78256, trivial, trivial, trivial⟩

theorem a78258 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78258 ⟨trivial, a78257, trivial⟩

theorem a78259 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1956.g78259 ⟨trivial, trivial, trivial⟩

theorem a78260 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78260 ⟨trivial, a78259, trivial⟩

theorem a78261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1956.g78261 ⟨trivial, a78260, trivial, trivial, trivial, trivial⟩

theorem a78262 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1956.g78262 ⟨a78261, a78258, trivial⟩

theorem a78263 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78263 ⟨trivial, a78262, trivial⟩

theorem a78264 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1956.g78264 ⟨trivial, trivial, trivial, trivial⟩

theorem a78265 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78265 ⟨trivial, a78264, trivial⟩

theorem a78266 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1956.g78266 ⟨trivial, a78265, trivial, trivial, trivial, trivial, trivial⟩

theorem a78267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1956.g78267 ⟨a78266, a78263, a78255, trivial, trivial⟩

theorem a78268 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1956.g78268 ⟨a78267, a78253, trivial⟩

theorem a78269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1956.g78269 ⟨trivial, trivial, trivial⟩

theorem a78270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78270 ⟨a78269, trivial⟩

theorem a78271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78271 ⟨trivial, a78270, trivial⟩

theorem a78272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78272 ⟨trivial, a78271, trivial⟩

theorem a78273 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1956.g78273 ⟨trivial, trivial, trivial⟩

theorem a78274 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1956.g78274 ⟨a78273, trivial⟩

theorem a78275 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1956.g78275 ⟨trivial, a78274, trivial⟩

theorem a78276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1956.g78276 ⟨trivial, a78275, trivial, trivial⟩

theorem a78277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1956.g78277 ⟨a78276, a78272, trivial⟩

theorem a78278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1956.g78278 ⟨trivial, trivial, trivial, trivial⟩

theorem a78279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1956.g78279 ⟨a78278, a78277, trivial⟩

theorem a78280 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1957.g78280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1957.g78281 ⟨a78280, trivial, trivial, trivial, trivial⟩

theorem a78282 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1957.g78282 ⟨a78281, a78279, trivial⟩

theorem a78283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1957.g78283 ⟨trivial, trivial, trivial, trivial⟩

theorem a78284 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1957.g78284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78285 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1957.g78285 ⟨a78284, trivial, trivial, trivial, a78283, trivial⟩

theorem a78286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1957.g78286 ⟨a78285, a78282, trivial⟩

theorem a78287 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78287 ⟨trivial, trivial, trivial⟩

theorem a78288 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78288 ⟨a78287, trivial⟩

theorem a78289 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78289 ⟨trivial, trivial, trivial⟩

theorem a78290 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78290 ⟨trivial, trivial, trivial⟩

theorem a78291 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1957.g78291 ⟨trivial, a78290, a78289, trivial⟩

theorem a78292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1957.g78292 ⟨a78291, a78288, a78286, trivial⟩

theorem a78293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78293 ⟨trivial, trivial, trivial⟩

theorem a78294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78294 ⟨a78293, trivial⟩

theorem a78295 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1957.g78295 ⟨trivial, a78294, trivial, trivial⟩

theorem a78296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78296 ⟨trivial, trivial, trivial⟩

theorem a78297 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1957.g78297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1957.g78298 ⟨a78297, a78296, a78295, trivial⟩

theorem a78299 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1957.g78299 ⟨trivial, trivial, trivial⟩

theorem a78300 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78300 ⟨a78299, trivial⟩

theorem a78301 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1957.g78301 ⟨trivial, trivial, a78300, trivial⟩

theorem a78302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1957.g78302 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1957.g78303 ⟨trivial, trivial, trivial, a78302, trivial⟩

theorem a78304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1957.g78304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78305 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1957.g78305 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78306 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1957.g78306 ⟨trivial, trivial, trivial, trivial, trivial, a78305, trivial⟩

theorem a78307 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1957.g78307 ⟨a78306, a78304, a78303, trivial⟩

theorem a78308 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78308 ⟨a78307, trivial⟩

theorem a78309 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1957.g78309 ⟨trivial, a78308, trivial⟩

theorem a78310 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1957.g78310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78311 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1957.g78311 ⟨trivial, trivial, a78310, trivial⟩

theorem a78312 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78312 ⟨a78311, trivial⟩

theorem a78313 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1957.g78313 ⟨trivial, a78312, trivial, trivial, trivial, trivial⟩

theorem a78314 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1957.g78314 ⟨a78313, a78309, a78301, trivial, trivial⟩

theorem a78315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1957.g78315 ⟨a78314, a78298, trivial⟩

theorem a78316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1957.g78316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78317 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78317 ⟨a78316, trivial⟩

theorem a78318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1957.g78318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78319 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1957.g78319 ⟨a78318, trivial⟩

theorem a78320 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1958.g78320 ⟨trivial, a78319, a78317, trivial⟩

theorem a78321 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1958.g78321 ⟨trivial, trivial, trivial⟩

theorem a78322 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1958.g78322 ⟨trivial, a78321, a78320, trivial⟩

theorem a78323 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78323 ⟨trivial, trivial, trivial, trivial⟩

theorem a78324 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1958.g78324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78325 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1958.g78325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78326 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78326 ⟨trivial, a78325, trivial⟩

theorem a78327 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1958.g78327 ⟨trivial, a78326, trivial, trivial, trivial, trivial⟩

theorem a78328 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1958.g78328 ⟨a78327, trivial⟩

theorem a78329 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1958.g78329 ⟨trivial, a78328, a78324, trivial⟩

theorem a78330 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1958.g78330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78331 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1958.g78331 ⟨a78330, a78329, trivial, trivial, trivial, a78323, trivial⟩

theorem a78332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1958.g78332 ⟨a78331, a78322, trivial, trivial⟩

theorem a78333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1958.g78333 ⟨a78332, a78315, trivial⟩

theorem a78334 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78334 ⟨trivial, trivial, trivial, trivial⟩

theorem a78335 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1958.g78335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1958.g78336 ⟨a78335, a78334, trivial⟩

theorem a78337 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78337 ⟨trivial, trivial, trivial, trivial⟩

theorem a78338 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78338 ⟨trivial, trivial, trivial, trivial⟩

theorem a78339 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1958.g78339 ⟨trivial, trivial, a78338, trivial⟩

theorem a78340 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1958.g78340 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1958.g78341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78342 ⟨trivial, a78341, trivial⟩

theorem a78343 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1958.g78343 ⟨trivial, a78342, a78340, trivial⟩

theorem a78344 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78344 ⟨trivial, a78343, trivial⟩

theorem a78345 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1958.g78345 ⟨trivial, a78344, trivial, trivial⟩

theorem a78346 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78346 ⟨trivial, trivial, trivial, trivial⟩

theorem a78347 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78347 ⟨trivial, a78346, trivial⟩

theorem a78348 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1958.g78348 ⟨trivial, a78347, trivial, trivial, trivial⟩

theorem a78349 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78349 ⟨trivial, a78348, trivial⟩

theorem a78350 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1958.g78350 ⟨trivial, a78349, trivial⟩

theorem a78351 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1958.g78351 ⟨trivial, trivial, trivial⟩

theorem a78352 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1958.g78352 ⟨trivial, a78351, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78353 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1958.g78353 ⟨a78352, a78350, a78345, a78339, trivial, trivial, a78337, trivial⟩

theorem a78354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1958.g78354 ⟨a78353, trivial, trivial, a78336, trivial⟩

theorem a78355 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1958.g78355 ⟨a78354, a78333, trivial⟩

theorem a78356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78356 ⟨trivial, trivial, trivial, trivial⟩

theorem a78357 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1958.g78357 ⟨trivial, trivial, a78356, trivial⟩

theorem a78358 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1958.g78358 ⟨trivial, trivial, trivial, trivial⟩

theorem a78359 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1958.g78359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78360 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1959.g78360 ⟨a78359, a78358, trivial, trivial, trivial, trivial⟩

theorem a78361 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1959.g78361 ⟨a78360, a78357, trivial, trivial⟩

theorem a78362 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1959.g78362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78363 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1959.g78363 ⟨a78362, a78361, trivial⟩

theorem a78364 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78364 ⟨trivial, trivial, trivial, trivial⟩

theorem a78365 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1959.g78365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1959.g78366 ⟨a78365, a78364, trivial⟩

theorem a78367 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78367 ⟨trivial, a78366, trivial⟩

theorem a78368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78368 ⟨trivial, trivial, trivial, trivial⟩

theorem a78369 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78369 ⟨trivial, trivial, trivial, trivial⟩

theorem a78370 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78370 ⟨trivial, a78369, trivial⟩

theorem a78371 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1959.g78371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78372 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1959.g78372 ⟨a78371, a78370, trivial, trivial, trivial, a78368, trivial⟩

theorem a78373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1959.g78373 ⟨a78372, a78367, a78363, trivial⟩

theorem a78374 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1959.g78374 ⟨trivial, trivial, trivial⟩

theorem a78375 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78375 ⟨trivial, trivial, trivial, trivial⟩

theorem a78376 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78376 ⟨trivial, a78375, trivial⟩

theorem a78377 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1959.g78377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78378 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1959.g78378 ⟨a78377, a78376, trivial⟩

theorem a78379 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78379 ⟨trivial, a78378, trivial⟩

theorem a78380 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1959.g78380 ⟨trivial, a78379, a78374, trivial⟩

theorem a78381 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78381 ⟨trivial, trivial, trivial, trivial⟩

theorem a78382 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78382 ⟨trivial, a78381, trivial⟩

theorem a78383 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1959.g78383 ⟨trivial, a78382, trivial, trivial, trivial, trivial, trivial⟩

theorem a78384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1959.g78384 ⟨a78383, trivial, trivial, trivial⟩

theorem a78385 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78385 ⟨trivial, a78384, trivial⟩

theorem a78386 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1959.g78386 ⟨trivial, trivial, trivial⟩

theorem a78387 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78387 ⟨trivial, a78386, trivial⟩

theorem a78388 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1959.g78388 ⟨trivial, a78387, trivial, trivial, trivial, trivial⟩

theorem a78389 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1959.g78389 ⟨a78388, a78385, trivial⟩

theorem a78390 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78390 ⟨trivial, a78389, trivial⟩

theorem a78391 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78391 ⟨trivial, trivial, trivial, trivial⟩

theorem a78392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78392 ⟨trivial, trivial, trivial, trivial⟩

theorem a78393 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78393 ⟨trivial, a78392, trivial⟩

theorem a78394 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1959.g78394 ⟨trivial, a78393, trivial, a78391, trivial⟩

theorem a78395 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78395 ⟨trivial, trivial, trivial, trivial⟩

theorem a78396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1959.g78396 ⟨trivial, trivial, trivial, trivial⟩

theorem a78397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78397 ⟨trivial, a78396, trivial⟩

theorem a78398 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1959.g78398 ⟨trivial, a78397, a78395, trivial⟩

theorem a78399 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1959.g78399 ⟨trivial, a78398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
