module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0356
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0357
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0358
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0359
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0088

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a14240 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0356.g14240 ⟨trivial, trivial, trivial, a14239, trivial⟩

theorem a14241 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14241 ⟨trivial, a14240, trivial⟩

theorem a14242 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0356.g14242 ⟨trivial, a14241, trivial, trivial, trivial, trivial, a14236, trivial⟩

theorem a14243 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0356.g14243 ⟨a14242, a14234, trivial, trivial, trivial, trivial, a14216, trivial⟩

theorem a14244 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0356.g14244 ⟨a14243, a14208, a14168, trivial, trivial, a14165, trivial⟩

theorem a14245 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0356.g14245 ⟨a14244, trivial, trivial⟩

theorem a14246 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0356.g14246 ⟨trivial, trivial, trivial⟩

theorem a14247 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14247 ⟨trivial, a14246, trivial⟩

theorem a14248 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0356.g14248 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14249 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14249 ⟨trivial, a14248, trivial⟩

theorem a14250 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0356.g14250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14249, trivial⟩

theorem a14251 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0356.g14251 ⟨a14250, a14247, trivial, trivial, trivial⟩

theorem a14252 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0356.g14252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14253 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0356.g14253 ⟨trivial, trivial, trivial, trivial, trivial, a14252, trivial⟩

theorem a14254 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0356.g14254 ⟨a14253, a14251, trivial⟩

theorem a14255 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0356.g14255 ⟨trivial, trivial, trivial, trivial⟩

theorem a14256 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14256 ⟨trivial, a14255, trivial⟩

theorem a14257 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14257 ⟨trivial, a14256, trivial⟩

theorem a14258 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0356.g14258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14259 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0356.g14259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14260 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0356.g14260 ⟨a14259, a14258, trivial⟩

theorem a14261 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14261 ⟨trivial, a14260, trivial⟩

theorem a14262 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0356.g14262 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14263 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0356.g14263 ⟨trivial, trivial, a14262, trivial⟩

theorem a14264 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0356.g14264 ⟨trivial, trivial, trivial, trivial⟩

theorem a14265 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14265 ⟨trivial, a14264, trivial⟩

theorem a14266 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0356.g14266 ⟨trivial, a14265, trivial, trivial, trivial, a14263, trivial⟩

theorem a14267 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0356.g14267 ⟨a14266, a14261, a14257, trivial, trivial, a14254, trivial⟩

theorem a14268 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0356.g14268 ⟨a14267, trivial, trivial⟩

theorem a14269 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0356.g14269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14270 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0356.g14270 ⟨a14269, trivial, trivial, trivial⟩

theorem a14271 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0356.g14271 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14272 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0356.g14272 ⟨a14271, a14270, trivial⟩

theorem a14273 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14273 ⟨trivial, a14272, trivial⟩

theorem a14274 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0356.g14274 ⟨trivial, trivial, trivial, trivial⟩

theorem a14275 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14275 ⟨trivial, a14274, trivial⟩

theorem a14276 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block0356.g14276 ⟨trivial, a14275, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14277 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0356.g14277 ⟨a14276, a14273, trivial, trivial⟩

theorem a14278 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0356.g14278 ⟨trivial, trivial, trivial, trivial⟩

theorem a14279 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0356.g14279 ⟨trivial, a14278, trivial⟩

theorem a14280 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0357.g14280 ⟨trivial, a14279, trivial, trivial, trivial⟩

theorem a14281 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0357.g14281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14280, trivial⟩

theorem a14282 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0357.g14282 ⟨a14281, trivial, trivial, trivial, a14277, trivial⟩

theorem a14283 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14283 ⟨a14282, a14268, trivial⟩

theorem a14284 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14284 ⟨trivial, a14283, trivial⟩

theorem a14285 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0357.g14285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14286 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0357.g14286 ⟨a14285, trivial⟩

theorem a14287 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0357.g14287 ⟨trivial, trivial, trivial, trivial, trivial, a14286, trivial⟩

theorem a14288 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0357.g14288 ⟨a14287, trivial, trivial⟩

theorem a14289 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0357.g14289 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14290 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0357.g14290 ⟨a14289, trivial, a14288, trivial⟩

theorem a14291 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0357.g14291 ⟨trivial, trivial, trivial, trivial⟩

theorem a14292 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14292 ⟨trivial, trivial, trivial⟩

theorem a14293 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0357.g14293 ⟨trivial, trivial, a14292, trivial⟩

theorem a14294 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0357.g14294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14295 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0357.g14295 ⟨a14294, trivial, trivial, trivial, trivial⟩

theorem a14296 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0357.g14296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14297 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0357.g14297 ⟨a14296, a14295, trivial⟩

theorem a14298 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14298 ⟨trivial, a14297, trivial⟩

theorem a14299 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0357.g14299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14300 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14300 ⟨trivial, a14299, trivial⟩

theorem a14301 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0357.g14301 ⟨trivial, trivial, trivial, trivial⟩

theorem a14302 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14302 ⟨trivial, a14301, trivial⟩

theorem a14303 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0357.g14303 ⟨trivial, a14302, trivial, trivial, trivial, trivial, a14300, trivial⟩

theorem a14304 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0357.g14304 ⟨a14303, a14298, trivial, trivial⟩

theorem a14305 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0357.g14305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14306 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0357.g14306 ⟨trivial, trivial, trivial, trivial, trivial, a14305, trivial⟩

theorem a14307 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0357.g14307 ⟨a14306, trivial, a14304, trivial⟩

theorem a14308 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14308 ⟨trivial, a14307, trivial⟩

theorem a14309 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0357.g14309 ⟨trivial, trivial, trivial, trivial⟩

theorem a14310 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0357.g14310 ⟨trivial, trivial, trivial, a14309, trivial⟩

theorem a14311 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0357.g14311 ⟨trivial, trivial, trivial⟩

theorem a14312 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14312 ⟨trivial, a14311, trivial⟩

theorem a14313 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0357.g14313 ⟨trivial, a14312, trivial, trivial, trivial⟩

theorem a14314 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0357.g14314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14315 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14315 ⟨trivial, a14314, trivial⟩

theorem a14316 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0357.g14316 ⟨trivial, a14315, trivial, a14313, trivial⟩

theorem a14317 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0357.g14317 ⟨trivial, a14316, trivial⟩

theorem a14318 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0357.g14318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14319 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0357.g14319 ⟨a14318, a14317, trivial, trivial, trivial, trivial, trivial, a14310, trivial⟩

theorem a14320 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block0358.g14320 ⟨a14319, a14308, a14293, a14291, trivial, trivial, a14290, trivial⟩

theorem a14321 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0358.g14321 ⟨a14320, a14284, trivial, trivial⟩

theorem a14322 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14322 ⟨trivial, trivial, trivial, trivial⟩

theorem a14323 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0358.g14323 ⟨a14322, trivial, trivial⟩

theorem a14324 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14324 ⟨trivial, trivial, trivial, trivial⟩

theorem a14325 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14325 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14326 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0358.g14326 ⟨trivial, trivial, a14325, trivial⟩

theorem a14327 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14328 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0358.g14328 ⟨a14327, a14326, trivial⟩

theorem a14329 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14329 ⟨trivial, trivial, trivial, trivial⟩

theorem a14330 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0358.g14330 ⟨trivial, trivial, trivial⟩

theorem a14331 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14331 ⟨trivial, a14330, trivial⟩

theorem a14332 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14332 ⟨trivial, trivial, trivial, trivial⟩

theorem a14333 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0358.g14333 ⟨trivial, trivial, trivial, trivial, trivial, a14332, trivial⟩

theorem a14334 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0358.g14334 ⟨a14333, a14331, a14329, trivial, trivial, a14328, trivial⟩

theorem a14335 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0358.g14335 ⟨a14334, a14324, trivial, trivial⟩

theorem a14336 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0358.g14336 ⟨trivial, trivial, trivial⟩

theorem a14337 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14337 ⟨trivial, a14336, trivial⟩

theorem a14338 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14338 ⟨trivial, a14337, trivial⟩

theorem a14339 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14339 ⟨trivial, trivial, trivial, trivial⟩

theorem a14340 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14340 ⟨trivial, trivial, trivial, trivial⟩

theorem a14341 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14341 ⟨trivial, a14340, trivial⟩

theorem a14342 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0358.g14342 ⟨trivial, a14341, trivial, trivial, trivial, trivial, trivial, a14339, trivial⟩

theorem a14343 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0358.g14343 ⟨a14342, a14338, trivial, trivial, trivial⟩

theorem a14344 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0358.g14344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14345 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14345 ⟨trivial, a14344, trivial⟩

theorem a14346 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0358.g14346 ⟨trivial, a14345, trivial, trivial⟩

theorem a14347 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0358.g14347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14348 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0358.g14348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14347, trivial⟩

theorem a14349 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block0358.g14349 ⟨a14348, trivial, a14346, trivial, trivial, a14343, trivial⟩

theorem a14350 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0358.g14350 ⟨a14349, trivial, a14335, trivial⟩

theorem a14351 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0358.g14351 ⟨trivial, trivial, trivial, trivial⟩

theorem a14352 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0358.g14352 ⟨trivial, a14351, trivial⟩

theorem a14353 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0358.g14353 ⟨a14352, a14350, trivial⟩

theorem a14354 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0358.g14354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14355 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0358.g14355 ⟨a14354, trivial, trivial, trivial⟩

theorem a14356 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0358.g14356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14357 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0358.g14357 ⟨trivial, trivial, trivial, trivial, trivial, a14356, trivial⟩

theorem a14358 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0358.g14358 ⟨a14357, trivial, trivial, a14355, trivial⟩

theorem a14359 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0358.g14359 ⟨trivial, trivial, trivial⟩

theorem a14360 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14360 ⟨trivial, a14359, trivial⟩

theorem a14361 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0359.g14361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14362 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0359.g14362 ⟨a14361, a14360, trivial, trivial, trivial⟩

theorem a14363 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0359.g14363 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14364 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0359.g14364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14363, trivial⟩

theorem a14365 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0359.g14365 ⟨a14364, trivial, trivial, a14362, trivial⟩

theorem a14366 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14366 ⟨trivial, a14365, trivial⟩

theorem a14367 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0359.g14367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14368 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0359.g14368 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14369 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0359.g14369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14370 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14370 ⟨trivial, a14369, trivial⟩

theorem a14371 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block0359.g14371 ⟨trivial, a14370, trivial, trivial, a14368, trivial⟩

theorem a14372 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14372 ⟨trivial, a14371, trivial⟩

theorem a14373 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0359.g14373 ⟨trivial, a14372, trivial, trivial, trivial, trivial, a14367, trivial⟩

theorem a14374 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0359.g14374 ⟨a14373, a14366, trivial, trivial, trivial, trivial, a14358, trivial⟩

theorem a14375 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0359.g14375 ⟨a14374, a14353, a14323, trivial, trivial⟩

theorem a14376 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14376 ⟨trivial, trivial, trivial, trivial⟩

theorem a14377 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14377 ⟨trivial, a14376, trivial⟩

theorem a14378 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0359.g14378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14379 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0359.g14379 ⟨a14378, a14377, trivial, trivial, trivial⟩

theorem a14380 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14380 ⟨trivial, a14379, trivial⟩

theorem a14381 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0359.g14381 ⟨a14380, a14375, trivial⟩

theorem a14382 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14382 ⟨trivial, trivial, trivial, trivial⟩

theorem a14383 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0359.g14383 ⟨trivial, trivial, trivial⟩

theorem a14384 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0359.g14384 ⟨trivial, a14383, trivial, trivial⟩

theorem a14385 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14385 ⟨trivial, trivial, trivial, trivial⟩

theorem a14386 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0359.g14386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14385, trivial⟩

theorem a14387 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0359.g14387 ⟨a14386, a14384, trivial, trivial⟩

theorem a14388 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14389 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0359.g14389 ⟨trivial, trivial, trivial, trivial, trivial, a14388, trivial⟩

theorem a14390 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0359.g14390 ⟨a14389, trivial, a14387, trivial⟩

theorem a14391 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14391 ⟨trivial, a14390, trivial⟩

theorem a14392 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14393 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0359.g14393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14394 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0359.g14394 ⟨trivial, trivial, trivial, a14393, trivial⟩

theorem a14395 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0359.g14395 ⟨trivial, a14394, trivial⟩

theorem a14396 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0359.g14396 ⟨trivial, a14395, trivial, trivial, trivial, trivial, trivial, a14392, trivial⟩

theorem a14397 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0359.g14397 ⟨a14396, a14391, a14382, trivial, trivial⟩

theorem a14398 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14398 ⟨trivial, trivial, trivial, trivial⟩

theorem a14399 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0359.g14399 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
