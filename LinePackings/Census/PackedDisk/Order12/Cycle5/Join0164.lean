module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0656
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0657
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0658
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0659
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0153
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0159
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0160
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0161
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0163

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a26240 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26240 ⟨trivial, a26239, trivial⟩

theorem a26241 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0656.g26241 ⟨a26240, a26238, trivial⟩

theorem a26242 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0656.g26242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26243 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26243 ⟨trivial, a26242, trivial⟩

theorem a26244 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0656.g26244 ⟨trivial, a26243, trivial, trivial, trivial, trivial, trivial⟩

theorem a26245 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0656.g26245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26246 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26246 ⟨trivial, trivial, trivial, trivial⟩

theorem a26247 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0656.g26247 ⟨trivial, trivial, a26246, trivial, trivial⟩

theorem a26248 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0656.g26248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26249 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26249 ⟨trivial, a26248, trivial⟩

theorem a26250 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0656.g26250 ⟨trivial, a26249, trivial, trivial, trivial, trivial⟩

theorem a26251 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0656.g26251 ⟨trivial, trivial, a26250, trivial⟩

theorem a26252 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26252 ⟨trivial, trivial, trivial, trivial⟩

theorem a26253 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0656.g26253 ⟨trivial, a26252, trivial, trivial⟩

theorem a26254 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26254 ⟨trivial, a26253, trivial⟩

theorem a26255 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0656.g26255 ⟨trivial, a26254, trivial, trivial, trivial, trivial⟩

theorem a26256 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0656.g26256 ⟨trivial, trivial, trivial⟩

theorem a26257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0656.g26257 ⟨trivial, a26256, trivial, trivial⟩

theorem a26258 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0656.g26258 ⟨trivial, a26257, trivial, trivial⟩

theorem a26259 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26259 ⟨trivial, trivial, trivial, trivial⟩

theorem a26260 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26260 ⟨trivial, trivial, trivial, trivial⟩

theorem a26261 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26261 ⟨trivial, a26260, trivial⟩

theorem a26262 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 18 Block0656.g26262 ⟨trivial, a26261, a26259, trivial, a26258, trivial⟩

theorem a26263 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26263 ⟨trivial, a26262, trivial⟩

theorem a26264 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0656.g26264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26265 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0656.g26265 ⟨a26264, a26263, trivial, trivial, trivial, a26255, trivial⟩

theorem a26266 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0656.g26266 ⟨trivial, a26265, trivial⟩

theorem a26267 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26267 ⟨trivial, trivial, trivial, trivial⟩

theorem a26268 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0656.g26268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26269 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0656.g26269 ⟨a26268, trivial⟩

theorem a26270 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 191 Block0656.g26270 ⟨a26269, trivial, a26267, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26271 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 46 Block0656.g26271 ⟨a26270, a26266, a26251, a26247, trivial, a26245, trivial, trivial, trivial, a26244, trivial⟩

theorem a26272 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0656.g26272 ⟨a26271, a26241, a26179, a26166, trivial, trivial, trivial, trivial, a26160, trivial⟩

theorem a26273 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0656.g26273 ⟨a26272, a26119, a25794, a25757, trivial, trivial, a25742, trivial⟩

theorem a26274 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0656.g26274 ⟨a26273, a25501, a24632, a24574, trivial⟩

theorem a26275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0656.g26275 ⟨trivial, trivial, trivial, trivial⟩

theorem a26276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0656.g26276 ⟨a26275, trivial, trivial⟩

theorem a26277 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0656.g26277 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26278 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0656.g26278 ⟨a26277, trivial, trivial, trivial⟩

theorem a26279 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0656.g26279 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26280 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0657.g26280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26281 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0657.g26281 ⟨a26280, trivial, trivial, a26279, trivial⟩

theorem a26282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0657.g26282 ⟨a26281, trivial, trivial, a26278, trivial⟩

theorem a26283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0657.g26283 ⟨a26282, a26276, trivial⟩

theorem a26284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0657.g26284 ⟨trivial, trivial, trivial⟩

theorem a26285 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26285 ⟨trivial, a26284, trivial⟩

theorem a26286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0657.g26286 ⟨a26285, a26283, trivial⟩

theorem a26287 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0657.g26287 ⟨trivial, trivial, trivial⟩

theorem a26288 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0657.g26288 ⟨trivial, trivial, trivial⟩

theorem a26289 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0657.g26289 ⟨trivial, trivial, trivial, trivial⟩

theorem a26290 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0657.g26290 ⟨a26289, a26288, a26287, trivial⟩

theorem a26291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0657.g26291 ⟨a26290, a26286, trivial⟩

theorem a26292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0657.g26292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0657.g26293 ⟨a26292, trivial, trivial, trivial⟩

theorem a26294 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0657.g26294 ⟨trivial, trivial, trivial⟩

theorem a26295 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0657.g26295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26296 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0657.g26296 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26297 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0657.g26297 ⟨a26296, trivial, trivial, trivial, a26295, trivial⟩

theorem a26298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0657.g26298 ⟨a26297, a26294, trivial, a26293, trivial⟩

theorem a26299 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0657.g26299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26300 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26300 ⟨trivial, a26299, trivial⟩

theorem a26301 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0657.g26301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0657.g26302 ⟨a26301, a26300, trivial, trivial, trivial, trivial⟩

theorem a26303 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0657.g26303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26304 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26304 ⟨trivial, a26303, trivial⟩

theorem a26305 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0657.g26305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26306 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0657.g26306 ⟨trivial, trivial, trivial, trivial, trivial, a26305, trivial⟩

theorem a26307 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0657.g26307 ⟨a26306, a26304, trivial, trivial, a26302, trivial⟩

theorem a26308 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0657.g26308 ⟨a26307, a26298, trivial⟩

theorem a26309 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0657.g26309 ⟨trivial, trivial, trivial, trivial⟩

theorem a26310 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26310 ⟨trivial, a26309, trivial⟩

theorem a26311 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0657.g26311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26312 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0657.g26312 ⟨a26311, a26310, trivial, trivial, trivial, trivial⟩

theorem a26313 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0657.g26313 ⟨trivial, trivial, trivial, trivial⟩

theorem a26314 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26314 ⟨trivial, a26313, trivial⟩

theorem a26315 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0657.g26315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26316 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0657.g26316 ⟨a26315, a26314, trivial, trivial, trivial, trivial⟩

theorem a26317 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0657.g26317 ⟨trivial, a26316, trivial⟩

theorem a26318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0657.g26318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26319 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0657.g26319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26320 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26320 ⟨trivial, a26319, trivial⟩

theorem a26321 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0658.g26321 ⟨trivial, a26320, trivial, trivial, trivial, trivial, a26318, trivial⟩

theorem a26322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0658.g26322 ⟨a26321, a26317, a26312, trivial⟩

theorem a26323 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26325 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26325 ⟨trivial, a26324, trivial⟩

theorem a26326 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0658.g26326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26327 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0658.g26327 ⟨a26326, a26325, a26323, trivial⟩

theorem a26328 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26328 ⟨trivial, a26327, trivial⟩

theorem a26329 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0658.g26329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26330 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0658.g26330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26331 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26331 ⟨trivial, a26330, trivial⟩

theorem a26332 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0658.g26332 ⟨trivial, a26331, trivial, a26329, trivial⟩

theorem a26333 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26333 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26334 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26334 ⟨trivial, a26333, trivial⟩

theorem a26335 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0658.g26335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26336 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0658.g26336 ⟨a26335, a26334, trivial, trivial, trivial, trivial, a26332, trivial⟩

theorem a26337 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0658.g26337 ⟨a26336, a26328, trivial, trivial, trivial, a26322, trivial⟩

theorem a26338 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0658.g26338 ⟨a26337, trivial, a26308, trivial⟩

theorem a26339 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0658.g26340 ⟨a26339, trivial, trivial, trivial⟩

theorem a26341 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0658.g26341 ⟨trivial, trivial, trivial⟩

theorem a26342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26343 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0658.g26343 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0658.g26344 ⟨a26343, trivial, trivial, trivial, a26342, trivial⟩

theorem a26345 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0658.g26345 ⟨a26344, a26341, a26340, trivial⟩

theorem a26346 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26346 ⟨trivial, a26345, trivial⟩

theorem a26347 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0658.g26347 ⟨trivial, trivial, trivial, trivial⟩

theorem a26348 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0658.g26348 ⟨a26347, a26346, trivial⟩

theorem a26349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26350 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0658.g26350 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26351 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0658.g26351 ⟨trivial, trivial, trivial, trivial, a26350, trivial⟩

theorem a26352 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0658.g26352 ⟨a26351, trivial, a26349, trivial⟩

theorem a26353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0658.g26353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0658.g26354 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26355 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26355 ⟨trivial, a26354, trivial⟩

theorem a26356 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0658.g26356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0658.g26357 ⟨a26356, a26355, trivial, a26353, trivial⟩

theorem a26358 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0658.g26358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26359 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0658.g26359 ⟨trivial, a26358, trivial⟩

theorem a26360 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0659.g26360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26361 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0659.g26361 ⟨trivial, trivial, trivial, trivial, trivial, a26360, trivial⟩

theorem a26362 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0659.g26362 ⟨a26361, a26359, trivial, trivial, a26357, trivial⟩

theorem a26363 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0659.g26363 ⟨a26362, a26352, trivial⟩

theorem a26364 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0659.g26364 ⟨trivial, trivial, trivial⟩

theorem a26365 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26365 ⟨trivial, a26364, trivial⟩

theorem a26366 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0659.g26366 ⟨a26365, a26363, trivial⟩

theorem a26367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26368 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0659.g26368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0659.g26369 ⟨a26368, trivial, trivial, trivial, a26367, trivial⟩

theorem a26370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26371 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26371 ⟨trivial, a26370, trivial⟩

theorem a26372 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0659.g26372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26373 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0659.g26373 ⟨trivial, trivial, trivial, trivial, trivial, a26372, trivial⟩

theorem a26374 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0659.g26374 ⟨a26373, a26371, a26369, trivial⟩

theorem a26375 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26377 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26377 ⟨trivial, a26376, trivial⟩

theorem a26378 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0659.g26378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0659.g26379 ⟨a26378, a26377, a26375, trivial⟩

theorem a26380 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26380 ⟨trivial, a26379, trivial⟩

theorem a26381 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0659.g26381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26382 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0659.g26382 ⟨trivial, trivial, trivial⟩

theorem a26383 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0659.g26383 ⟨trivial, a26382, trivial, a26381, trivial⟩

theorem a26384 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26385 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26385 ⟨trivial, a26384, trivial⟩

theorem a26386 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0659.g26386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26387 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0659.g26387 ⟨a26386, a26385, trivial, trivial, trivial, trivial, a26383, trivial⟩

theorem a26388 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0659.g26388 ⟨a26387, a26380, trivial, a26374, trivial⟩

theorem a26389 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0659.g26389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26390 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0659.g26390 ⟨a26389, trivial, trivial, trivial, trivial⟩

theorem a26391 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26391 ⟨trivial, a26390, trivial⟩

theorem a26392 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26392 ⟨trivial, a26391, trivial⟩

theorem a26393 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0659.g26394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26395 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26395 ⟨trivial, a26394, trivial⟩

theorem a26396 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0659.g26396 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26397 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0659.g26397 ⟨trivial, trivial, trivial, trivial, trivial, a26396, trivial⟩

theorem a26398 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0659.g26398 ⟨a26397, a26395, a26393, trivial⟩

theorem a26399 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0659.g26399 ⟨trivial, a26398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
