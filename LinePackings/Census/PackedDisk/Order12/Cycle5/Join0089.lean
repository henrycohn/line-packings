module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0356
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0357
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0358
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0359
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0088

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a14240 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0356.g14240 ⟨a14239, trivial⟩

theorem a14241 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0356.g14241 ⟨a14240, trivial, trivial, trivial⟩

theorem a14242 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0356.g14242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14243 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0356.g14243 ⟨a14242, trivial⟩

theorem a14244 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0356.g14244 ⟨trivial, a14243, trivial, trivial, trivial⟩

theorem a14245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0356.g14245 ⟨a14244, trivial, a14241, trivial⟩

theorem a14246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0356.g14246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14247 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0356.g14247 ⟨a14246, trivial⟩

theorem a14248 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14248 ⟨trivial, a14247, trivial⟩

theorem a14249 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0356.g14249 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14250 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0356.g14250 ⟨a14249, trivial⟩

theorem a14251 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0356.g14251 ⟨trivial, a14250, trivial, trivial, trivial, trivial⟩

theorem a14252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0356.g14252 ⟨a14251, a14248, trivial, trivial, trivial⟩

theorem a14253 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14253 ⟨a14252, a14245, trivial⟩

theorem a14254 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0356.g14254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0356.g14255 ⟨a14254, trivial, trivial, trivial⟩

theorem a14256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14256 ⟨a14255, a14253, trivial⟩

theorem a14257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0356.g14257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0356.g14258 ⟨a14257, trivial, trivial, trivial, trivial⟩

theorem a14259 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14259 ⟨a14258, a14256, trivial⟩

theorem a14260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0356.g14260 ⟨trivial, trivial, trivial⟩

theorem a14261 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14261 ⟨trivial, a14260, trivial⟩

theorem a14262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0356.g14262 ⟨trivial, trivial, a14261, trivial⟩

theorem a14263 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0356.g14263 ⟨trivial, trivial, trivial⟩

theorem a14264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14264 ⟨trivial, a14263, trivial⟩

theorem a14265 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0356.g14265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14266 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0356.g14266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14267 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0356.g14267 ⟨a14266, trivial, trivial, trivial, trivial, trivial, trivial, a14265, trivial⟩

theorem a14268 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0356.g14268 ⟨a14267, a14264, trivial, trivial, a14262, trivial⟩

theorem a14269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14269 ⟨a14268, a14259, trivial⟩

theorem a14270 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0356.g14270 ⟨trivial, trivial, trivial⟩

theorem a14271 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14271 ⟨trivial, a14270, trivial⟩

theorem a14272 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14272 ⟨a14271, a14269, trivial⟩

theorem a14273 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0356.g14273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14274 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0356.g14274 ⟨trivial, trivial, a14273, trivial⟩

theorem a14275 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14275 ⟨trivial, a14274, trivial⟩

theorem a14276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14276 ⟨trivial, a14275, trivial⟩

theorem a14277 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0356.g14277 ⟨trivial, a14276, trivial⟩

theorem a14278 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0356.g14278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0356.g14279 ⟨a14278, a14277, trivial⟩

theorem a14280 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0357.g14280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14281 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0357.g14281 ⟨trivial, trivial, trivial⟩

theorem a14282 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0357.g14282 ⟨trivial, trivial, a14281, trivial⟩

theorem a14283 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0357.g14283 ⟨trivial, trivial, trivial, trivial⟩

theorem a14284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14284 ⟨trivial, a14283, trivial⟩

theorem a14285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14285 ⟨trivial, a14284, trivial⟩

theorem a14286 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14286 ⟨trivial, a14285, trivial⟩

theorem a14287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0357.g14287 ⟨trivial, trivial, trivial⟩

theorem a14288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14288 ⟨trivial, a14287, trivial⟩

theorem a14289 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14289 ⟨trivial, a14288, trivial⟩

theorem a14290 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0357.g14290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14291 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0357.g14291 ⟨a14290, a14289, a14286, trivial⟩

theorem a14292 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14292 ⟨trivial, a14291, trivial⟩

theorem a14293 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0357.g14293 ⟨trivial, trivial, trivial, trivial⟩

theorem a14294 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0357.g14294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14295 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14295 ⟨trivial, a14294, trivial⟩

theorem a14296 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0357.g14296 ⟨trivial, a14295, trivial, trivial, trivial, trivial, trivial, trivial, a14293, trivial⟩

theorem a14297 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0357.g14297 ⟨a14296, a14292, a14282, a14280, trivial, trivial, a14279, trivial⟩

theorem a14298 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0357.g14298 ⟨a14297, a14272, trivial, trivial⟩

theorem a14299 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0357.g14299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0357.g14300 ⟨a14299, trivial, trivial⟩

theorem a14301 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0357.g14301 ⟨trivial, trivial, a14300, trivial⟩

theorem a14302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0357.g14302 ⟨trivial, trivial, trivial⟩

theorem a14303 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0357.g14303 ⟨a14302, trivial⟩

theorem a14304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0357.g14304 ⟨a14303, trivial, trivial⟩

theorem a14305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14305 ⟨trivial, a14304, trivial⟩

theorem a14306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14306 ⟨trivial, a14305, trivial⟩

theorem a14307 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0357.g14307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0357.g14308 ⟨a14307, trivial, trivial, trivial⟩

theorem a14309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0357.g14309 ⟨a14308, a14306, trivial⟩

theorem a14310 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14310 ⟨trivial, a14309, trivial⟩

theorem a14311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0357.g14311 ⟨trivial, trivial, trivial, trivial⟩

theorem a14312 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0357.g14312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14313 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0357.g14313 ⟨a14312, trivial, trivial, trivial, a14311, trivial⟩

theorem a14314 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0357.g14314 ⟨a14313, a14310, trivial⟩

theorem a14315 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14315 ⟨trivial, a14314, trivial⟩

theorem a14316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0357.g14316 ⟨trivial, trivial, trivial, trivial⟩

theorem a14317 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0357.g14317 ⟨trivial, trivial, trivial, trivial⟩

theorem a14318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0357.g14318 ⟨trivial, trivial, trivial⟩

theorem a14319 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0357.g14319 ⟨trivial, a14318, trivial⟩

theorem a14320 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14320 ⟨trivial, a14319, trivial⟩

theorem a14321 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14321 ⟨trivial, a14320, trivial⟩

theorem a14322 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0358.g14322 ⟨trivial, a14321, trivial, trivial⟩

theorem a14323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0358.g14323 ⟨trivial, trivial, trivial⟩

theorem a14324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14324 ⟨trivial, a14323, trivial⟩

theorem a14325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14325 ⟨trivial, a14324, trivial⟩

theorem a14326 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14326 ⟨trivial, a14325, trivial⟩

theorem a14327 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0358.g14327 ⟨trivial, trivial, a14326, trivial⟩

theorem a14328 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14328 ⟨trivial, a14327, trivial⟩

theorem a14329 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0358.g14329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14330 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0358.g14330 ⟨a14329, a14328, a14322, a14317, trivial, trivial, a14316, trivial⟩

theorem a14331 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0358.g14331 ⟨a14330, a14315, trivial, trivial⟩

theorem a14332 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14332 ⟨trivial, a14331, trivial⟩

theorem a14333 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0358.g14333 ⟨trivial, trivial, trivial⟩

theorem a14334 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14334 ⟨trivial, a14333, trivial⟩

theorem a14335 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0358.g14335 ⟨trivial, a14334, trivial, trivial, trivial⟩

theorem a14336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0358.g14336 ⟨trivial, trivial, trivial⟩

theorem a14337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14337 ⟨trivial, a14336, trivial⟩

theorem a14338 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14338 ⟨trivial, a14337, trivial⟩

theorem a14339 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14339 ⟨trivial, a14338, trivial⟩

theorem a14340 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14340 ⟨trivial, a14339, trivial⟩

theorem a14341 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0358.g14341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14342 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0358.g14342 ⟨a14341, a14340, a14335, trivial, trivial⟩

theorem a14343 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0358.g14343 ⟨trivial, trivial, trivial⟩

theorem a14344 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0358.g14344 ⟨trivial, trivial, a14343, trivial⟩

theorem a14345 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14345 ⟨trivial, a14344, trivial⟩

theorem a14346 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0358.g14346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14347 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0358.g14347 ⟨a14346, a14345, trivial, trivial, trivial⟩

theorem a14348 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14348 ⟨trivial, a14347, trivial⟩

theorem a14349 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0358.g14349 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14350 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0358.g14350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14351 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0358.g14351 ⟨trivial, a14350, trivial⟩

theorem a14352 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0358.g14352 ⟨trivial, a14351, trivial, trivial, trivial, trivial, trivial, trivial, a14349, trivial⟩

theorem a14353 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0358.g14353 ⟨a14352, a14348, trivial, trivial, trivial, trivial, a14342, trivial⟩

theorem a14354 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0358.g14354 ⟨a14353, a14332, a14301, a14298, trivial⟩

theorem a14355 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0358.g14355 ⟨trivial, trivial, trivial, trivial⟩

theorem a14356 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0358.g14356 ⟨a14355, trivial, trivial⟩

theorem a14357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0358.g14357 ⟨trivial, trivial, trivial⟩

theorem a14358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0358.g14358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14359 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0358.g14359 ⟨a14358, a14357, trivial⟩

theorem a14360 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0359.g14360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14361 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0359.g14361 ⟨a14360, trivial, trivial, trivial, trivial, trivial⟩

theorem a14362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0359.g14362 ⟨a14361, a14359, trivial⟩

theorem a14363 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0359.g14363 ⟨trivial, trivial, trivial, trivial⟩

theorem a14364 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0359.g14364 ⟨a14363, trivial, a14362, trivial⟩

theorem a14365 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0359.g14365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0359.g14366 ⟨a14365, trivial, trivial, trivial⟩

theorem a14367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0359.g14367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0359.g14368 ⟨a14367, a14366, trivial⟩

theorem a14369 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0359.g14369 ⟨trivial, trivial, trivial, trivial⟩

theorem a14370 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0359.g14370 ⟨trivial, a14369, trivial, trivial, trivial, trivial, trivial⟩

theorem a14371 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0359.g14371 ⟨a14370, trivial, trivial, trivial⟩

theorem a14372 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0359.g14372 ⟨a14371, a14368, trivial⟩

theorem a14373 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0359.g14373 ⟨trivial, trivial, trivial⟩

theorem a14374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14374 ⟨trivial, a14373, trivial⟩

theorem a14375 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0359.g14375 ⟨trivial, trivial, trivial, trivial⟩

theorem a14376 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0359.g14376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14377 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 47 Block0359.g14377 ⟨a14376, trivial, a14375, trivial, trivial, trivial, trivial, trivial⟩

theorem a14378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0359.g14378 ⟨a14377, trivial, trivial, a14374, trivial⟩

theorem a14379 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0359.g14379 ⟨a14378, a14372, trivial⟩

theorem a14380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0359.g14380 ⟨trivial, trivial, trivial⟩

theorem a14381 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0359.g14381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0359.g14382 ⟨a14381, a14380, trivial⟩

theorem a14383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0359.g14383 ⟨trivial, trivial, trivial⟩

theorem a14384 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14384 ⟨trivial, a14383, trivial⟩

theorem a14385 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0359.g14385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0359.g14386 ⟨a14385, a14384, a14382, trivial⟩

theorem a14387 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0359.g14387 ⟨trivial, trivial, trivial⟩

theorem a14388 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14388 ⟨trivial, a14387, trivial⟩

theorem a14389 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0359.g14389 ⟨trivial, a14388, trivial, trivial⟩

theorem a14390 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0359.g14390 ⟨trivial, trivial, trivial⟩

theorem a14391 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14391 ⟨trivial, a14390, trivial⟩

theorem a14392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14392 ⟨trivial, a14391, trivial⟩

theorem a14393 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0359.g14393 ⟨trivial, trivial, trivial, trivial⟩

theorem a14394 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0359.g14394 ⟨trivial, trivial, trivial, a14393, trivial⟩

theorem a14395 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0359.g14395 ⟨trivial, trivial, trivial, trivial⟩

theorem a14396 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0359.g14396 ⟨trivial, a14395, trivial⟩

theorem a14397 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0359.g14397 ⟨trivial, a14396, trivial, trivial⟩

theorem a14398 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0359.g14398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14399 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 94 Block0359.g14399 ⟨a14398, trivial, a14397, trivial, trivial, trivial, trivial, a14394, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
