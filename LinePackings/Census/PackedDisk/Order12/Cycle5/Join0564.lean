module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2256
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2257
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2258
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2259
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0563

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90240 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2256.g90240 ⟨trivial, a90239, trivial, trivial, trivial, trivial, trivial, trivial, a90237, trivial⟩

theorem a90241 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2256.g90241 ⟨a90240, a90236, trivial, trivial, trivial, trivial, a90226, trivial⟩

theorem a90242 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2256.g90242 ⟨a90241, a90221, trivial, a90206, trivial⟩

theorem a90243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2256.g90243 ⟨trivial, trivial, trivial, trivial⟩

theorem a90244 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2256.g90244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90245 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2256.g90245 ⟨a90244, trivial, trivial, a90243, trivial⟩

theorem a90246 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90246 ⟨trivial, a90245, trivial⟩

theorem a90247 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2256.g90247 ⟨a90246, trivial⟩

theorem a90248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2256.g90248 ⟨trivial, trivial, trivial⟩

theorem a90249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90249 ⟨trivial, a90248, trivial⟩

theorem a90250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2256.g90250 ⟨trivial, a90249, trivial, trivial⟩

theorem a90251 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2256.g90251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90252 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2256.g90252 ⟨a90251, trivial, trivial, a90250, trivial⟩

theorem a90253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2256.g90253 ⟨trivial, trivial, trivial, trivial⟩

theorem a90254 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2256.g90254 ⟨trivial, trivial, trivial, a90253, trivial⟩

theorem a90255 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90255 ⟨trivial, a90254, trivial⟩

theorem a90256 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2256.g90256 ⟨trivial, a90255, a90252, trivial⟩

theorem a90257 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2256.g90257 ⟨a90256, a90247, a90242, trivial⟩

theorem a90258 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2256.g90258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90259 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90259 ⟨trivial, a90258, trivial⟩

theorem a90260 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2256.g90260 ⟨trivial, a90259, trivial, trivial, trivial, trivial⟩

theorem a90261 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90261 ⟨trivial, a90260, trivial⟩

theorem a90262 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2256.g90262 ⟨a90261, trivial⟩

theorem a90263 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2256.g90263 ⟨trivial, a90262, trivial, trivial, trivial⟩

theorem a90264 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2256.g90264 ⟨a90263, trivial⟩

theorem a90265 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2256.g90265 ⟨a90264, trivial⟩

theorem a90266 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2256.g90266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2256.g90267 ⟨a90266, trivial, trivial, trivial, trivial⟩

theorem a90268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90268 ⟨trivial, a90267, trivial⟩

theorem a90269 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2256.g90269 ⟨trivial, trivial, trivial⟩

theorem a90270 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90270 ⟨trivial, a90269, trivial⟩

theorem a90271 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2256.g90271 ⟨trivial, a90270, trivial, trivial, trivial, trivial⟩

theorem a90272 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2256.g90272 ⟨a90271, a90268, trivial⟩

theorem a90273 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90273 ⟨trivial, a90272, trivial⟩

theorem a90274 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2256.g90274 ⟨trivial, trivial, trivial, trivial⟩

theorem a90275 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2256.g90275 ⟨a90274, trivial⟩

theorem a90276 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2256.g90276 ⟨trivial, a90275, trivial, trivial, trivial⟩

theorem a90277 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2256.g90277 ⟨trivial, trivial, trivial, trivial⟩

theorem a90278 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2256.g90278 ⟨trivial, a90277, trivial⟩

theorem a90279 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2256.g90279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90280 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 11 Block2257.g90280 ⟨a90279, a90278, trivial, a90276, trivial, trivial, trivial⟩

theorem a90281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2257.g90281 ⟨a90280, a90273, trivial, trivial⟩

theorem a90282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2257.g90282 ⟨a90281, a90265, trivial⟩

theorem a90283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2257.g90283 ⟨trivial, trivial, trivial⟩

theorem a90284 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90284 ⟨a90283, trivial⟩

theorem a90285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2257.g90285 ⟨trivial, a90284, trivial, trivial⟩

theorem a90286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2257.g90286 ⟨trivial, trivial, trivial⟩

theorem a90287 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2257.g90288 ⟨a90287, a90286, a90285, trivial⟩

theorem a90289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2257.g90289 ⟨trivial, trivial, trivial, trivial⟩

theorem a90290 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90291 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2257.g90291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2257.g90292 ⟨a90291, trivial, trivial, trivial, a90290, trivial⟩

theorem a90293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2257.g90293 ⟨a90292, trivial, a90289, trivial⟩

theorem a90294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90294 ⟨a90293, trivial⟩

theorem a90295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2257.g90295 ⟨trivial, a90294, trivial⟩

theorem a90296 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2257.g90296 ⟨trivial, trivial, trivial, trivial⟩

theorem a90297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2257.g90297 ⟨a90296, a90295, trivial⟩

theorem a90298 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2257.g90298 ⟨trivial, trivial, trivial⟩

theorem a90299 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90299 ⟨a90298, trivial⟩

theorem a90300 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2257.g90300 ⟨trivial, a90299, trivial, trivial⟩

theorem a90301 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90301 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2257.g90303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90304 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2257.g90304 ⟨trivial, trivial, trivial, trivial, trivial, a90303, trivial⟩

theorem a90305 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2257.g90305 ⟨a90304, a90302, a90301, trivial⟩

theorem a90306 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90306 ⟨a90305, trivial⟩

theorem a90307 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2257.g90307 ⟨trivial, a90306, trivial⟩

theorem a90308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2257.g90308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90309 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2257.g90309 ⟨trivial, trivial, trivial, a90308, trivial⟩

theorem a90310 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90311 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2257.g90311 ⟨trivial, a90310, a90309, trivial⟩

theorem a90312 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90312 ⟨a90311, trivial⟩

theorem a90313 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2257.g90313 ⟨trivial, a90312, trivial, trivial, trivial, trivial⟩

theorem a90314 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2257.g90314 ⟨a90313, a90307, a90300, trivial, trivial⟩

theorem a90315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2257.g90315 ⟨a90314, a90297, a90288, trivial⟩

theorem a90316 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2257.g90316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90317 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2257.g90317 ⟨a90316, trivial⟩

theorem a90318 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2257.g90318 ⟨trivial, a90317, trivial, trivial⟩

theorem a90319 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2257.g90319 ⟨trivial, trivial, a90318, trivial⟩

theorem a90320 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2258.g90320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90321 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2258.g90321 ⟨a90320, trivial, trivial, trivial, trivial⟩

theorem a90322 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90322 ⟨trivial, a90321, trivial⟩

theorem a90323 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2258.g90323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90324 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2258.g90324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a90323, trivial⟩

theorem a90325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2258.g90325 ⟨a90324, a90322, trivial, trivial, trivial, trivial⟩

theorem a90326 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2258.g90326 ⟨a90325, trivial⟩

theorem a90327 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90327 ⟨trivial, a90326, trivial⟩

theorem a90328 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2258.g90328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90329 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2258.g90329 ⟨a90328, a90327, trivial⟩

theorem a90330 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2258.g90330 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90331 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2258.g90331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90332 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90332 ⟨trivial, a90331, trivial⟩

theorem a90333 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2258.g90333 ⟨trivial, a90332, trivial, trivial, trivial, trivial, trivial⟩

theorem a90334 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2258.g90334 ⟨a90333, trivial⟩

theorem a90335 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90335 ⟨trivial, a90334, trivial⟩

theorem a90336 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2258.g90336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90337 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2258.g90337 ⟨trivial, trivial, trivial, trivial, trivial, a90336, trivial⟩

theorem a90338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2258.g90338 ⟨a90337, a90335, trivial, trivial, trivial, a90330, trivial⟩

theorem a90339 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2258.g90339 ⟨a90338, a90329, a90319, trivial, trivial⟩

theorem a90340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2258.g90340 ⟨a90339, a90315, trivial⟩

theorem a90341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2258.g90341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2258.g90342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2258.g90343 ⟨a90342, a90341, trivial⟩

theorem a90344 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2258.g90344 ⟨trivial, trivial, trivial, trivial⟩

theorem a90345 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2258.g90345 ⟨trivial, trivial, trivial, trivial⟩

theorem a90346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2258.g90346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2258.g90347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90348 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90348 ⟨trivial, a90347, trivial⟩

theorem a90349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2258.g90349 ⟨trivial, a90348, trivial, a90346, trivial⟩

theorem a90350 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2258.g90350 ⟨a90349, trivial⟩

theorem a90351 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90351 ⟨trivial, a90350, trivial⟩

theorem a90352 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2258.g90352 ⟨trivial, trivial, trivial, trivial⟩

theorem a90353 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90353 ⟨trivial, a90352, trivial⟩

theorem a90354 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2258.g90354 ⟨trivial, a90353, a90351, trivial⟩

theorem a90355 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2258.g90355 ⟨trivial, trivial, trivial, trivial⟩

theorem a90356 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90356 ⟨trivial, a90355, trivial⟩

theorem a90357 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2258.g90357 ⟨trivial, a90356, trivial, trivial, trivial, trivial⟩

theorem a90358 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90358 ⟨trivial, a90357, trivial⟩

theorem a90359 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2258.g90359 ⟨trivial, a90358, trivial⟩

theorem a90360 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2259.g90360 ⟨trivial, trivial, trivial⟩

theorem a90361 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2259.g90361 ⟨a90360, trivial⟩

theorem a90362 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2259.g90362 ⟨a90361, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90363 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2259.g90363 ⟨a90362, a90359, a90354, a90345, trivial, trivial, a90344, trivial⟩

theorem a90364 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2259.g90364 ⟨a90363, trivial, trivial, a90343, trivial⟩

theorem a90365 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2259.g90365 ⟨a90364, a90340, trivial⟩

theorem a90366 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2259.g90366 ⟨trivial, trivial, trivial⟩

theorem a90367 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2259.g90367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2259.g90368 ⟨a90367, a90366, trivial, trivial, trivial⟩

theorem a90369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2259.g90369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90370 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2259.g90370 ⟨a90369, a90368, trivial⟩

theorem a90371 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2259.g90371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90372 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2259.g90372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2259.g90373 ⟨a90372, a90371, trivial⟩

theorem a90374 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90374 ⟨trivial, a90373, trivial⟩

theorem a90375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2259.g90375 ⟨trivial, trivial, trivial, trivial⟩

theorem a90376 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2259.g90376 ⟨trivial, trivial, trivial, trivial⟩

theorem a90377 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90377 ⟨trivial, a90376, trivial⟩

theorem a90378 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2259.g90378 ⟨trivial, a90377, trivial, trivial, trivial, a90375, trivial⟩

theorem a90379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2259.g90379 ⟨a90378, a90374, a90370, trivial⟩

theorem a90380 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2259.g90380 ⟨trivial, trivial, trivial, trivial⟩

theorem a90381 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90381 ⟨trivial, a90380, trivial⟩

theorem a90382 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2259.g90382 ⟨trivial, a90381, trivial, trivial, trivial, trivial, trivial⟩

theorem a90383 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2259.g90383 ⟨a90382, trivial, trivial, trivial, trivial⟩

theorem a90384 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90384 ⟨trivial, a90383, trivial⟩

theorem a90385 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2259.g90385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90386 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2259.g90386 ⟨a90385, a90384, trivial⟩

theorem a90387 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90387 ⟨trivial, a90386, trivial⟩

theorem a90388 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2259.g90388 ⟨trivial, trivial, trivial, trivial⟩

theorem a90389 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2259.g90389 ⟨trivial, trivial, trivial, trivial⟩

theorem a90390 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90390 ⟨trivial, a90389, trivial⟩

theorem a90391 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2259.g90391 ⟨trivial, a90390, trivial, a90388, trivial⟩

theorem a90392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2259.g90392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2259.g90393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90394 ⟨trivial, a90393, trivial⟩

theorem a90395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2259.g90395 ⟨trivial, a90394, a90392, trivial⟩

theorem a90396 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90396 ⟨trivial, a90395, trivial⟩

theorem a90397 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2259.g90397 ⟨trivial, a90396, trivial⟩

theorem a90398 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2259.g90398 ⟨trivial, trivial, a90397, trivial⟩

theorem a90399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2259.g90399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
