module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0656
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0657
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0658
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0659
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0163

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a26240 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0656.g26240 ⟨trivial, a26239, trivial, trivial, trivial, a26237, trivial⟩

theorem a26241 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0656.g26241 ⟨a26240, a26236, trivial, trivial, trivial⟩

theorem a26242 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26242 ⟨a26241, a26231, trivial⟩

theorem a26243 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0656.g26243 ⟨trivial, trivial, trivial, trivial⟩

theorem a26244 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26244 ⟨trivial, a26243, trivial⟩

theorem a26245 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0656.g26245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26246 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0656.g26246 ⟨a26245, a26244, trivial, trivial⟩

theorem a26247 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26247 ⟨a26246, a26242, trivial⟩

theorem a26248 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0656.g26248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26249 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0656.g26249 ⟨a26248, trivial, trivial⟩

theorem a26250 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26250 ⟨trivial, a26249, trivial⟩

theorem a26251 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0656.g26251 ⟨trivial, trivial, trivial, trivial⟩

theorem a26252 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26252 ⟨trivial, a26251, trivial⟩

theorem a26253 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0656.g26253 ⟨trivial, a26252, trivial, trivial, trivial, trivial⟩

theorem a26254 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0656.g26254 ⟨a26253, a26250, trivial, trivial⟩

theorem a26255 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0656.g26255 ⟨trivial, trivial, trivial, trivial⟩

theorem a26256 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26256 ⟨trivial, a26255, trivial⟩

theorem a26257 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0656.g26257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26258 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0656.g26258 ⟨a26257, a26256, trivial, trivial, trivial⟩

theorem a26259 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26259 ⟨a26258, a26254, trivial⟩

theorem a26260 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0656.g26260 ⟨trivial, trivial, trivial, trivial⟩

theorem a26261 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26261 ⟨a26260, a26259, trivial⟩

theorem a26262 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26262 ⟨trivial, a26261, trivial⟩

theorem a26263 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0656.g26263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26264 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0656.g26264 ⟨a26263, trivial, trivial, trivial, trivial⟩

theorem a26265 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26265 ⟨trivial, a26264, trivial⟩

theorem a26266 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0656.g26266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26267 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26267 ⟨trivial, a26266, trivial⟩

theorem a26268 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0656.g26268 ⟨trivial, a26267, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26269 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0656.g26269 ⟨a26268, a26265, trivial, trivial, trivial⟩

theorem a26270 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0656.g26270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26271 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26271 ⟨a26270, a26269, trivial⟩

theorem a26272 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0656.g26272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26273 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26273 ⟨a26272, a26271, trivial⟩

theorem a26274 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0656.g26274 ⟨trivial, trivial, trivial, trivial⟩

theorem a26275 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0656.g26275 ⟨trivial, a26274, trivial⟩

theorem a26276 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0656.g26276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26277 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0656.g26277 ⟨a26276, a26275, trivial, trivial, trivial⟩

theorem a26278 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0656.g26278 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26279 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0656.g26279 ⟨a26278, a26277, trivial⟩

theorem a26280 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0657.g26280 ⟨trivial, trivial, trivial⟩

theorem a26281 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26281 ⟨trivial, a26280, trivial⟩

theorem a26282 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0657.g26282 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26283 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0657.g26283 ⟨a26282, a26281, a26279, trivial⟩

theorem a26284 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26284 ⟨trivial, a26283, trivial⟩

theorem a26285 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0657.g26285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26286 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26286 ⟨trivial, a26285, trivial⟩

theorem a26287 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0657.g26287 ⟨trivial, trivial, a26286, trivial⟩

theorem a26288 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0657.g26288 ⟨trivial, trivial, trivial, trivial⟩

theorem a26289 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0657.g26289 ⟨trivial, trivial, trivial, a26288, trivial⟩

theorem a26290 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26290 ⟨trivial, a26289, trivial⟩

theorem a26291 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0657.g26291 ⟨trivial, a26290, trivial, trivial, trivial, trivial, trivial, trivial, a26287, trivial⟩

theorem a26292 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0657.g26292 ⟨a26291, a26284, trivial, trivial, trivial, a26273, trivial⟩

theorem a26293 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0657.g26293 ⟨a26292, a26262, a26247, trivial⟩

theorem a26294 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0657.g26294 ⟨trivial, trivial, trivial, trivial⟩

theorem a26295 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0657.g26295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26296 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0657.g26296 ⟨a26295, trivial, a26294, trivial⟩

theorem a26297 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0657.g26297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26298 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26298 ⟨trivial, a26297, trivial⟩

theorem a26299 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0657.g26299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26300 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0657.g26300 ⟨a26299, a26298, trivial, trivial, trivial⟩

theorem a26301 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0657.g26301 ⟨a26300, a26296, trivial⟩

theorem a26302 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0657.g26302 ⟨trivial, trivial, trivial, trivial⟩

theorem a26303 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0657.g26303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26304 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0657.g26304 ⟨a26303, trivial, trivial, trivial, trivial⟩

theorem a26305 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0657.g26305 ⟨a26304, trivial, trivial, trivial⟩

theorem a26306 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0657.g26306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26307 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0657.g26307 ⟨a26306, trivial, trivial, trivial⟩

theorem a26308 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0657.g26308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26309 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26309 ⟨trivial, a26308, trivial⟩

theorem a26310 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0657.g26310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26311 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0657.g26311 ⟨a26310, a26309, trivial, trivial, a26307, trivial⟩

theorem a26312 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0657.g26312 ⟨a26311, a26305, trivial⟩

theorem a26313 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0657.g26313 ⟨trivial, a26312, trivial⟩

theorem a26314 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0657.g26314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26315 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0657.g26315 ⟨trivial, trivial, a26314, trivial⟩

theorem a26316 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0657.g26316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26317 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0657.g26317 ⟨a26316, a26315, trivial⟩

theorem a26318 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0657.g26318 ⟨trivial, trivial, trivial, trivial⟩

theorem a26319 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0657.g26319 ⟨trivial, trivial, trivial, trivial⟩

theorem a26320 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0658.g26320 ⟨trivial, trivial, trivial, trivial⟩

theorem a26321 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26321 ⟨trivial, a26320, trivial⟩

theorem a26322 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0658.g26322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26323 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0658.g26323 ⟨a26322, a26321, a26319, trivial⟩

theorem a26324 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26324 ⟨trivial, a26323, trivial⟩

theorem a26325 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0658.g26325 ⟨trivial, trivial, trivial, trivial⟩

theorem a26326 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26327 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26327 ⟨trivial, a26326, trivial⟩

theorem a26328 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0658.g26328 ⟨trivial, a26327, trivial, trivial, trivial, trivial, a26325, trivial⟩

theorem a26329 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0658.g26329 ⟨a26328, a26324, a26318, trivial, trivial, a26317, trivial⟩

theorem a26330 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0658.g26330 ⟨a26329, a26313, a26302, a26301, trivial⟩

theorem a26331 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26332 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0658.g26332 ⟨a26331, trivial⟩

theorem a26333 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0658.g26333 ⟨a26332, a26330, trivial⟩

theorem a26334 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26335 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0658.g26335 ⟨a26334, trivial⟩

theorem a26336 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26336 ⟨trivial, a26335, trivial⟩

theorem a26337 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0658.g26337 ⟨a26336, a26333, trivial⟩

theorem a26338 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0658.g26338 ⟨trivial, trivial, trivial⟩

theorem a26339 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26340 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0658.g26340 ⟨trivial, trivial, trivial, trivial, a26339, trivial⟩

theorem a26341 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0658.g26341 ⟨a26340, a26338, trivial, trivial, trivial⟩

theorem a26342 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26343 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26343 ⟨trivial, a26342, trivial⟩

theorem a26344 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0658.g26344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26345 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0658.g26345 ⟨a26344, a26343, trivial, trivial, trivial⟩

theorem a26346 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0658.g26346 ⟨a26345, a26341, trivial⟩

theorem a26347 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0658.g26347 ⟨trivial, trivial, trivial⟩

theorem a26348 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0658.g26348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26349 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0658.g26349 ⟨a26348, a26347, trivial, trivial⟩

theorem a26350 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26350 ⟨trivial, a26349, trivial⟩

theorem a26351 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0658.g26351 ⟨trivial, trivial, trivial, trivial⟩

theorem a26352 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26353 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0658.g26353 ⟨trivial, a26352, trivial⟩

theorem a26354 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0658.g26354 ⟨trivial, a26353, trivial, trivial, trivial, trivial, a26351, trivial⟩

theorem a26355 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0658.g26355 ⟨a26354, a26350, trivial, trivial, trivial⟩

theorem a26356 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0658.g26356 ⟨a26355, a26346, trivial⟩

theorem a26357 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0658.g26357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26358 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0658.g26358 ⟨a26357, trivial, trivial, trivial⟩

theorem a26359 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0658.g26359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26360 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26360 ⟨trivial, a26359, trivial⟩

theorem a26361 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0659.g26361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26362 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0659.g26362 ⟨a26361, a26360, trivial, trivial, trivial⟩

theorem a26363 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0659.g26363 ⟨a26362, a26358, trivial⟩

theorem a26364 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0659.g26364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26365 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0659.g26365 ⟨a26364, trivial, trivial⟩

theorem a26366 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0659.g26366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26367 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0659.g26367 ⟨a26366, trivial, trivial, trivial⟩

theorem a26368 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26368 ⟨trivial, a26367, trivial⟩

theorem a26369 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0659.g26369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26370 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0659.g26370 ⟨a26369, a26368, trivial, trivial, a26365, trivial⟩

theorem a26371 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0659.g26371 ⟨a26370, a26363, trivial⟩

theorem a26372 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26372 ⟨trivial, a26371, trivial⟩

theorem a26373 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0659.g26373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26374 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0659.g26374 ⟨a26373, trivial, trivial, trivial, trivial, trivial⟩

theorem a26375 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0659.g26375 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26376 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0659.g26376 ⟨a26375, a26374, trivial⟩

theorem a26377 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0659.g26377 ⟨trivial, trivial, trivial, trivial⟩

theorem a26378 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26378 ⟨trivial, a26377, trivial⟩

theorem a26379 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0659.g26379 ⟨trivial, a26378, trivial, trivial, trivial, trivial, trivial⟩

theorem a26380 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0659.g26380 ⟨a26379, a26376, trivial⟩

theorem a26381 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0659.g26381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26382 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0659.g26382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26383 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0659.g26383 ⟨a26382, a26381, trivial⟩

theorem a26384 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0659.g26384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26385 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0659.g26385 ⟨a26384, trivial, trivial⟩

theorem a26386 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26386 ⟨trivial, a26385, trivial⟩

theorem a26387 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0659.g26387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26388 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0659.g26388 ⟨a26387, a26386, a26383, trivial⟩

theorem a26389 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26389 ⟨trivial, a26388, trivial⟩

theorem a26390 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0659.g26390 ⟨trivial, trivial, trivial⟩

theorem a26391 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0659.g26391 ⟨trivial, trivial, a26390, trivial⟩

theorem a26392 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0659.g26392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26393 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26393 ⟨trivial, a26392, trivial⟩

theorem a26394 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0659.g26394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26395 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0659.g26395 ⟨a26394, a26393, trivial, trivial, trivial, trivial, trivial, a26391, trivial⟩

theorem a26396 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0659.g26396 ⟨a26395, a26389, trivial, trivial, trivial, a26380, trivial⟩

theorem a26397 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0659.g26397 ⟨a26396, a26372, a26356, trivial⟩

theorem a26398 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0659.g26398 ⟨trivial, trivial, trivial, trivial⟩

theorem a26399 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0659.g26399 ⟨trivial, a26398, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
