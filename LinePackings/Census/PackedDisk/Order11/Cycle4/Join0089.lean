module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0356
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0357
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0358
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0359
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0088

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a14240 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0356.g14240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14241 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0356.g14241 ⟨a14240, trivial, trivial⟩

theorem a14242 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0356.g14242 ⟨a14241, trivial⟩

theorem a14243 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0356.g14243 ⟨trivial, trivial, trivial⟩

theorem a14244 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14244 ⟨trivial, a14243, trivial⟩

theorem a14245 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0356.g14245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14246 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0356.g14246 ⟨a14245, a14244, trivial, trivial, trivial, trivial⟩

theorem a14247 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14247 ⟨trivial, a14246, trivial⟩

theorem a14248 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14248 ⟨trivial, a14247, trivial⟩

theorem a14249 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14249 ⟨trivial, a14248, trivial⟩

theorem a14250 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0356.g14250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14251 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0356.g14251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14252 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14252 ⟨trivial, a14251, trivial⟩

theorem a14253 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0356.g14253 ⟨trivial, trivial, a14252, trivial⟩

theorem a14254 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14254 ⟨trivial, a14253, trivial⟩

theorem a14255 : GoodAt (mkPar 11 4) tab11 [7, 3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0356.g14255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14256 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 47 Block0356.g14256 ⟨a14255, a14254, trivial, a14250, trivial, trivial, trivial, trivial, trivial⟩

theorem a14257 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0356.g14257 ⟨a14256, a14249, trivial, trivial, trivial⟩

theorem a14258 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0356.g14258 ⟨a14257, a14242, trivial⟩

theorem a14259 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0356.g14259 ⟨trivial, trivial, trivial⟩

theorem a14260 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0356.g14260 ⟨trivial, trivial, trivial⟩

theorem a14261 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0356.g14261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14262 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0356.g14262 ⟨a14261, trivial, trivial, trivial, trivial⟩

theorem a14263 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14263 ⟨trivial, a14262, trivial⟩

theorem a14264 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14264 ⟨trivial, a14263, trivial⟩

theorem a14265 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14265 ⟨trivial, a14264, trivial⟩

theorem a14266 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0356.g14266 ⟨trivial, a14265, a14260, trivial⟩

theorem a14267 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14267 ⟨trivial, a14266, trivial⟩

theorem a14268 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0356.g14268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14269 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14269 ⟨trivial, a14268, trivial⟩

theorem a14270 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0356.g14270 ⟨trivial, a14269, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14271 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0356.g14271 ⟨a14270, a14267, trivial, trivial, a14259, trivial⟩

theorem a14272 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0356.g14272 ⟨a14271, a14258, trivial⟩

theorem a14273 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0356.g14273 ⟨trivial, trivial, trivial, trivial⟩

theorem a14274 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14274 ⟨trivial, a14273, trivial⟩

theorem a14275 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0356.g14275 ⟨trivial, a14274, trivial, trivial, trivial, trivial, trivial⟩

theorem a14276 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0356.g14276 ⟨a14275, trivial, trivial⟩

theorem a14277 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0356.g14277 ⟨a14276, trivial⟩

theorem a14278 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0356.g14278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14279 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14279 ⟨trivial, a14278, trivial⟩

theorem a14280 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0357.g14280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14281 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14281 ⟨a14280, a14279, trivial⟩

theorem a14282 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14282 ⟨trivial, a14281, trivial⟩

theorem a14283 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0357.g14283 ⟨trivial, trivial, trivial, trivial⟩

theorem a14284 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14284 ⟨trivial, a14283, trivial⟩

theorem a14285 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0357.g14285 ⟨trivial, a14284, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14286 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0357.g14286 ⟨a14285, a14282, trivial, trivial, trivial⟩

theorem a14287 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14287 ⟨a14286, a14277, trivial⟩

theorem a14288 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0357.g14288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14289 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0357.g14289 ⟨a14288, trivial, trivial, trivial⟩

theorem a14290 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0357.g14290 ⟨a14289, trivial, trivial⟩

theorem a14291 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14291 ⟨trivial, trivial, trivial⟩

theorem a14292 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14292 ⟨trivial, a14291, trivial⟩

theorem a14293 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0357.g14293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14294 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0357.g14294 ⟨a14293, a14292, trivial, trivial, trivial⟩

theorem a14295 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14295 ⟨a14294, a14290, trivial⟩

theorem a14296 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14296 ⟨trivial, a14295, trivial⟩

theorem a14297 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14297 ⟨trivial, trivial, trivial⟩

theorem a14298 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14298 ⟨trivial, trivial, trivial⟩

theorem a14299 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14299 ⟨trivial, a14298, trivial⟩

theorem a14300 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0357.g14300 ⟨trivial, a14299, trivial, trivial⟩

theorem a14301 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14301 ⟨trivial, a14300, trivial⟩

theorem a14302 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0357.g14302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14303 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0357.g14303 ⟨a14302, a14301, trivial, trivial, a14297, trivial⟩

theorem a14304 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0357.g14304 ⟨a14303, a14296, a14287, trivial⟩

theorem a14305 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14305 ⟨trivial, a14304, trivial⟩

theorem a14306 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0357.g14306 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14307 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0357.g14307 ⟨a14306, trivial, trivial⟩

theorem a14308 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14308 ⟨trivial, trivial, trivial⟩

theorem a14309 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14309 ⟨trivial, a14308, trivial⟩

theorem a14310 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14310 ⟨trivial, a14309, trivial⟩

theorem a14311 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0357.g14311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14312 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0357.g14312 ⟨a14311, a14310, a14307, trivial⟩

theorem a14313 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0357.g14313 ⟨trivial, trivial, trivial, trivial⟩

theorem a14314 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14314 ⟨trivial, a14313, trivial⟩

theorem a14315 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0357.g14315 ⟨trivial, a14314, trivial, trivial, trivial, trivial⟩

theorem a14316 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0357.g14316 ⟨a14315, trivial, trivial⟩

theorem a14317 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14317 ⟨trivial, trivial, trivial⟩

theorem a14318 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0357.g14318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14319 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14319 ⟨a14318, a14317, trivial⟩

theorem a14320 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14320 ⟨trivial, a14319, trivial⟩

theorem a14321 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14321 ⟨trivial, trivial, trivial, trivial⟩

theorem a14322 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14322 ⟨trivial, a14321, trivial⟩

theorem a14323 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0358.g14323 ⟨trivial, a14322, trivial, trivial, trivial, trivial, trivial⟩

theorem a14324 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0358.g14324 ⟨a14323, a14320, trivial, a14316, trivial⟩

theorem a14325 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14325 ⟨trivial, a14324, trivial⟩

theorem a14326 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0358.g14326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14327 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14327 ⟨trivial, trivial, trivial, trivial⟩

theorem a14328 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14328 ⟨trivial, a14327, trivial⟩

theorem a14329 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0358.g14329 ⟨trivial, a14328, trivial, trivial, trivial, trivial⟩

theorem a14330 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14330 ⟨trivial, a14329, trivial⟩

theorem a14331 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0358.g14331 ⟨trivial, a14330, trivial, trivial, trivial, trivial, trivial, a14326, trivial⟩

theorem a14332 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0358.g14332 ⟨a14331, a14325, trivial, trivial, trivial, trivial, trivial, a14312, trivial⟩

theorem a14333 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0358.g14333 ⟨a14332, a14305, trivial, trivial, a14272, trivial⟩

theorem a14334 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0358.g14334 ⟨a14333, a14239, a14169, trivial⟩

theorem a14335 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14336 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0358.g14336 ⟨a14335, trivial, trivial⟩

theorem a14337 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0358.g14337 ⟨a14336, trivial⟩

theorem a14338 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0358.g14338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14339 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0358.g14339 ⟨a14338, trivial, trivial, trivial⟩

theorem a14340 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0358.g14340 ⟨a14339, a14337, trivial⟩

theorem a14341 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0358.g14341 ⟨trivial, trivial, trivial⟩

theorem a14342 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14342 ⟨trivial, a14341, trivial⟩

theorem a14343 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14343 ⟨trivial, a14342, trivial⟩

theorem a14344 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14345 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0358.g14345 ⟨a14344, a14343, a14340, trivial⟩

theorem a14346 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14346 ⟨trivial, a14345, trivial⟩

theorem a14347 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0358.g14347 ⟨a14346, a14334, trivial⟩

theorem a14348 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0358.g14348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14349 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14349 ⟨trivial, a14348, trivial⟩

theorem a14350 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14350 ⟨trivial, a14349, trivial⟩

theorem a14351 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0358.g14351 ⟨trivial, a14350, trivial, trivial⟩

theorem a14352 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14352 ⟨trivial, a14351, trivial⟩

theorem a14353 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14354 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0358.g14354 ⟨a14353, a14352, trivial, trivial, trivial, trivial, trivial⟩

theorem a14355 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0358.g14355 ⟨a14354, trivial, trivial⟩

theorem a14356 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0358.g14356 ⟨a14355, trivial⟩

theorem a14357 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0358.g14357 ⟨trivial, trivial, trivial⟩

theorem a14358 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14358 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14359 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0358.g14359 ⟨a14358, a14357, trivial⟩

theorem a14360 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14360 ⟨trivial, a14359, trivial⟩

theorem a14361 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14361 ⟨trivial, a14360, trivial⟩

theorem a14362 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14362 ⟨trivial, trivial, trivial, trivial⟩

theorem a14363 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14363 ⟨trivial, trivial, trivial, trivial⟩

theorem a14364 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14364 ⟨trivial, a14363, trivial⟩

theorem a14365 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0359.g14365 ⟨trivial, a14364, trivial, trivial, trivial, trivial, trivial, a14362, trivial⟩

theorem a14366 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0359.g14366 ⟨a14365, a14361, trivial, trivial, trivial⟩

theorem a14367 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0359.g14367 ⟨a14366, a14356, trivial⟩

theorem a14368 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14369 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0359.g14369 ⟨a14368, trivial⟩

theorem a14370 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14370 ⟨trivial, a14369, trivial⟩

theorem a14371 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0359.g14371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14372 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14372 ⟨trivial, a14371, trivial⟩

theorem a14373 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14373 ⟨trivial, a14372, trivial⟩

theorem a14374 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block0359.g14374 ⟨trivial, a14373, a14370, trivial, trivial, trivial, trivial⟩

theorem a14375 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0359.g14375 ⟨a14374, trivial, trivial, trivial⟩

theorem a14376 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0359.g14376 ⟨a14375, trivial⟩

theorem a14377 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0359.g14377 ⟨trivial, trivial, trivial⟩

theorem a14378 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14378 ⟨trivial, a14377, trivial⟩

theorem a14379 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0359.g14379 ⟨trivial, a14378, trivial, trivial⟩

theorem a14380 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14380 ⟨trivial, a14379, trivial⟩

theorem a14381 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0359.g14381 ⟨trivial, a14380, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14382 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0359.g14382 ⟨a14381, trivial, trivial, trivial⟩

theorem a14383 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0359.g14383 ⟨a14382, a14376, trivial⟩

theorem a14384 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0359.g14384 ⟨trivial, trivial, trivial⟩

theorem a14385 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0359.g14385 ⟨trivial, trivial, trivial⟩

theorem a14386 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14386 ⟨trivial, a14385, trivial⟩

theorem a14387 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14387 ⟨trivial, a14386, trivial⟩

theorem a14388 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0359.g14388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14389 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0359.g14389 ⟨a14388, a14387, trivial, trivial, a14384, trivial⟩

theorem a14390 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0359.g14390 ⟨a14389, a14383, trivial⟩

theorem a14391 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14391 ⟨trivial, a14390, trivial⟩

theorem a14392 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14393 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0359.g14393 ⟨a14392, trivial, trivial⟩

theorem a14394 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0359.g14394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14395 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0359.g14395 ⟨a14394, a14393, trivial⟩

theorem a14396 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14396 ⟨trivial, trivial, trivial, trivial⟩

theorem a14397 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14398 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0359.g14398 ⟨a14397, trivial, trivial⟩

theorem a14399 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0359.g14399 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
