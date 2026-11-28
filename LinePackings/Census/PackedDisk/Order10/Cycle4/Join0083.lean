module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0332
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0333
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0334
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0335
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0081
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0082

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a13280 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0332.g13280 ⟨a13279, a13278, a13276, a13275, trivial, trivial, a13274, trivial⟩

theorem a13281 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0332.g13281 ⟨a13280, a13273, a13269, trivial⟩

theorem a13282 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13282 ⟨trivial, a13281, trivial⟩

theorem a13283 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0332.g13283 ⟨trivial, trivial, trivial⟩

theorem a13284 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0332.g13284 ⟨trivial, a13283, trivial, trivial, trivial⟩

theorem a13285 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0332.g13285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13286 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0332.g13286 ⟨trivial, trivial, trivial, trivial⟩

theorem a13287 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0332.g13287 ⟨trivial, trivial, trivial, trivial⟩

theorem a13288 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13288 ⟨trivial, a13287, trivial⟩

theorem a13289 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0332.g13289 ⟨trivial, a13288, trivial, a13286, trivial⟩

theorem a13290 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13290 ⟨trivial, a13289, trivial⟩

theorem a13291 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0332.g13291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13292 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0332.g13292 ⟨a13291, a13290, trivial, a13285, trivial, trivial, a13284, trivial⟩

theorem a13293 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0332.g13293 ⟨a13292, a13282, a13266, a13264, trivial⟩

theorem a13294 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0332.g13294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13295 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13295 ⟨trivial, a13294, trivial⟩

theorem a13296 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0332.g13296 ⟨a13295, a13293, trivial⟩

theorem a13297 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0332.g13297 ⟨trivial, trivial, trivial⟩

theorem a13298 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13298 ⟨trivial, a13297, trivial⟩

theorem a13299 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0332.g13299 ⟨trivial, a13298, trivial, trivial⟩

theorem a13300 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0332.g13300 ⟨trivial, trivial, trivial⟩

theorem a13301 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0332.g13301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13302 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0332.g13302 ⟨a13301, trivial, a13300, trivial⟩

theorem a13303 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13303 ⟨trivial, a13302, trivial⟩

theorem a13304 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0332.g13304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13305 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0332.g13305 ⟨a13304, a13303, trivial, trivial, a13299, trivial⟩

theorem a13306 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0332.g13306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13307 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0332.g13307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13308 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0332.g13308 ⟨trivial, trivial, a13307, trivial⟩

theorem a13309 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0332.g13309 ⟨trivial, trivial, trivial⟩

theorem a13310 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13310 ⟨trivial, a13309, trivial⟩

theorem a13311 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0332.g13311 ⟨trivial, a13310, trivial, trivial, trivial⟩

theorem a13312 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0332.g13312 ⟨trivial, trivial, trivial⟩

theorem a13313 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0332.g13313 ⟨trivial, trivial, trivial, a13312, trivial⟩

theorem a13314 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13314 ⟨trivial, a13313, trivial⟩

theorem a13315 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0332.g13315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13316 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0332.g13316 ⟨a13315, a13314, trivial, trivial, a13311, trivial⟩

theorem a13317 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0332.g13317 ⟨trivial, a13316, trivial⟩

theorem a13318 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0332.g13318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13319 : GoodAt (mkPar 10 4) tab10 [6, 7, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0332.g13319 ⟨a13318, trivial⟩

theorem a13320 : GoodAt (mkPar 10 4) tab10 [7, 6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0333.g13320 ⟨a13319, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13321 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0333.g13321 ⟨a13320, a13317, a13308, a13306, trivial, trivial, trivial, a13305, trivial⟩

theorem a13322 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0333.g13322 ⟨a13321, a13296, a13253, a13245, trivial, trivial, a13244, trivial⟩

theorem a13323 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0333.g13323 ⟨a13322, a13201, a13032, a13018, trivial⟩

theorem a13324 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0333.g13324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13325 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0333.g13325 ⟨a13324, trivial, trivial⟩

theorem a13326 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13326 ⟨trivial, a13325, trivial⟩

theorem a13327 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0333.g13327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13328 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0333.g13328 ⟨a13327, a13326, trivial, trivial⟩

theorem a13329 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0333.g13329 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13330 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0333.g13330 ⟨a13329, trivial, trivial⟩

theorem a13331 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0333.g13331 ⟨trivial, trivial, trivial⟩

theorem a13332 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13332 ⟨trivial, a13331, trivial⟩

theorem a13333 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0333.g13333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13334 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0333.g13334 ⟨a13333, a13332, a13330, trivial⟩

theorem a13335 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13335 ⟨trivial, a13334, trivial⟩

theorem a13336 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0333.g13336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13337 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0333.g13337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13338 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13338 ⟨trivial, a13337, trivial⟩

theorem a13339 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0333.g13339 ⟨trivial, a13338, trivial, trivial, trivial, trivial, a13336, trivial⟩

theorem a13340 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0333.g13340 ⟨a13339, a13335, trivial, a13328, trivial⟩

theorem a13341 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13341 ⟨trivial, a13340, trivial⟩

theorem a13342 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0333.g13342 ⟨a13341, a13323, trivial⟩

theorem a13343 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0333.g13343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13344 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13344 ⟨trivial, a13343, trivial⟩

theorem a13345 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13345 ⟨trivial, a13344, trivial⟩

theorem a13346 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0333.g13346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13347 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0333.g13347 ⟨a13346, a13345, trivial, trivial⟩

theorem a13348 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0333.g13348 ⟨a13347, trivial⟩

theorem a13349 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0333.g13349 ⟨trivial, trivial, trivial, trivial⟩

theorem a13350 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13350 ⟨trivial, a13349, trivial⟩

theorem a13351 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13351 ⟨trivial, a13350, trivial⟩

theorem a13352 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0333.g13352 ⟨trivial, trivial, a13351, trivial⟩

theorem a13353 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0333.g13353 ⟨trivial, trivial, trivial, trivial⟩

theorem a13354 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13354 ⟨trivial, a13353, trivial⟩

theorem a13355 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0333.g13355 ⟨trivial, a13354, trivial⟩

theorem a13356 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0333.g13356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13357 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0333.g13357 ⟨a13356, a13355, trivial, trivial, trivial⟩

theorem a13358 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0333.g13358 ⟨trivial, trivial, trivial, trivial⟩

theorem a13359 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0333.g13359 ⟨trivial, a13358, trivial, trivial, trivial, trivial, trivial⟩

theorem a13360 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0334.g13360 ⟨a13359, a13357, trivial⟩

theorem a13361 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0334.g13361 ⟨trivial, trivial, trivial, trivial⟩

theorem a13362 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0334.g13362 ⟨trivial, trivial, trivial, trivial⟩

theorem a13363 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13363 ⟨trivial, a13362, trivial⟩

theorem a13364 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0334.g13364 ⟨trivial, a13363, trivial, trivial⟩

theorem a13365 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0334.g13365 ⟨trivial, trivial, trivial⟩

theorem a13366 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13366 ⟨trivial, a13365, trivial⟩

theorem a13367 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0334.g13367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13368 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0334.g13368 ⟨a13367, a13366, a13364, trivial, trivial, a13361, trivial⟩

theorem a13369 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0334.g13369 ⟨a13368, a13360, trivial⟩

theorem a13370 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13370 ⟨trivial, a13369, trivial⟩

theorem a13371 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0334.g13371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13372 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13372 ⟨trivial, a13371, trivial⟩

theorem a13373 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13373 ⟨trivial, a13372, trivial⟩

theorem a13374 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0334.g13374 ⟨trivial, trivial, trivial, trivial⟩

theorem a13375 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0334.g13375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13376 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13376 ⟨trivial, a13375, trivial⟩

theorem a13377 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0334.g13377 ⟨trivial, trivial, trivial⟩

theorem a13378 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13378 ⟨trivial, a13377, trivial⟩

theorem a13379 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0334.g13379 ⟨trivial, a13378, a13376, trivial⟩

theorem a13380 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13380 ⟨trivial, a13379, trivial⟩

theorem a13381 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0334.g13381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13382 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0334.g13382 ⟨a13381, a13380, a13374, trivial, trivial, a13373, trivial⟩

theorem a13383 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0334.g13383 ⟨a13382, a13370, a13352, a13348, trivial⟩

theorem a13384 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0334.g13384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13385 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0334.g13385 ⟨trivial, trivial, trivial, trivial⟩

theorem a13386 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0334.g13386 ⟨a13385, trivial⟩

theorem a13387 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13387 ⟨trivial, a13386, trivial⟩

theorem a13388 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0334.g13388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13389 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0334.g13389 ⟨a13388, trivial, a13387, trivial⟩

theorem a13390 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0334.g13390 ⟨trivial, trivial, a13389, trivial⟩

theorem a13391 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0334.g13391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13392 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13392 ⟨trivial, a13391, trivial⟩

theorem a13393 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0334.g13393 ⟨trivial, a13392, trivial, trivial⟩

theorem a13394 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0334.g13394 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13395 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0334.g13395 ⟨a13394, a13393, trivial, trivial, trivial⟩

theorem a13396 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0334.g13396 ⟨a13395, trivial⟩

theorem a13397 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0334.g13397 ⟨trivial, trivial, trivial, trivial⟩

theorem a13398 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0334.g13398 ⟨trivial, a13397, trivial⟩

theorem a13399 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0334.g13399 ⟨trivial, a13398, trivial, trivial⟩

theorem a13400 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0335.g13400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13401 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 11 Block0335.g13401 ⟨a13400, trivial, a13399, trivial, trivial, trivial⟩

theorem a13402 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13402 ⟨a13401, a13396, trivial⟩

theorem a13403 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0335.g13403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13404 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0335.g13404 ⟨a13403, trivial, trivial⟩

theorem a13405 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13405 ⟨trivial, a13404, trivial⟩

theorem a13406 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0335.g13406 ⟨trivial, trivial, trivial, trivial⟩

theorem a13407 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0335.g13407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13408 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13408 ⟨a13407, a13406, trivial⟩

theorem a13409 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0335.g13409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13410 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13410 ⟨a13409, a13408, trivial⟩

theorem a13411 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13411 ⟨trivial, a13410, trivial⟩

theorem a13412 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0335.g13412 ⟨trivial, a13411, a13405, trivial⟩

theorem a13413 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0335.g13413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13414 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0335.g13414 ⟨a13413, trivial, trivial, trivial⟩

theorem a13415 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0335.g13415 ⟨trivial, trivial, trivial, trivial⟩

theorem a13416 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0335.g13416 ⟨trivial, a13415, trivial, trivial, trivial, trivial, trivial⟩

theorem a13417 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13417 ⟨a13416, a13414, trivial⟩

theorem a13418 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0335.g13418 ⟨trivial, trivial, trivial, trivial⟩

theorem a13419 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0335.g13419 ⟨trivial, trivial, a13418, trivial, trivial, trivial, trivial⟩

theorem a13420 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13420 ⟨a13419, a13417, trivial⟩

theorem a13421 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13421 ⟨trivial, a13420, trivial⟩

theorem a13422 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0335.g13422 ⟨trivial, trivial, trivial⟩

theorem a13423 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0335.g13423 ⟨trivial, trivial, a13422, trivial⟩

theorem a13424 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0335.g13424 ⟨trivial, trivial, trivial, trivial⟩

theorem a13425 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0335.g13425 ⟨trivial, trivial, trivial, trivial⟩

theorem a13426 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0335.g13426 ⟨trivial, trivial, a13425, trivial⟩

theorem a13427 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13427 ⟨trivial, a13426, trivial⟩

theorem a13428 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0335.g13428 ⟨trivial, a13427, a13424, trivial⟩

theorem a13429 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0335.g13429 ⟨trivial, trivial, trivial⟩

theorem a13430 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0335.g13430 ⟨trivial, trivial, a13429, trivial⟩

theorem a13431 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13431 ⟨trivial, a13430, trivial⟩

theorem a13432 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0335.g13432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13433 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0335.g13433 ⟨a13432, a13431, a13428, trivial, trivial, trivial, a13423, trivial⟩

theorem a13434 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0335.g13434 ⟨a13433, a13421, a13412, a13402, trivial⟩

theorem a13435 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0335.g13435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13436 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0335.g13436 ⟨trivial, a13435, trivial⟩

theorem a13437 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0335.g13437 ⟨a13436, a13434, trivial⟩

theorem a13438 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0335.g13438 ⟨trivial, trivial, trivial⟩

theorem a13439 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0335.g13439 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
