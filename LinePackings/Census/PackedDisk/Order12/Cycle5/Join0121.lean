module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0484
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0485
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0486
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0487
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0120

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a19360 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0484.g19360 ⟨trivial, trivial, trivial⟩

theorem a19361 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19361 ⟨trivial, a19360, trivial⟩

theorem a19362 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0484.g19362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19363 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0484.g19363 ⟨trivial, trivial, trivial, trivial⟩

theorem a19364 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19364 ⟨trivial, a19363, trivial⟩

theorem a19365 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19365 ⟨trivial, a19364, trivial⟩

theorem a19366 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0484.g19366 ⟨trivial, trivial, a19365, trivial, trivial, trivial, trivial, a19362, trivial⟩

theorem a19367 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0484.g19367 ⟨a19366, a19361, trivial, trivial, a19359, trivial⟩

theorem a19368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0484.g19368 ⟨a19367, a19353, trivial⟩

theorem a19369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19369 ⟨trivial, a19368, trivial⟩

theorem a19370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0484.g19370 ⟨trivial, trivial, trivial, trivial⟩

theorem a19371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19371 ⟨trivial, a19370, trivial⟩

theorem a19372 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19372 ⟨trivial, a19371, trivial⟩

theorem a19373 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19373 ⟨trivial, a19372, trivial⟩

theorem a19374 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0484.g19374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0484.g19375 ⟨a19374, a19373, trivial⟩

theorem a19376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0484.g19376 ⟨trivial, trivial, trivial⟩

theorem a19377 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19377 ⟨trivial, a19376, trivial⟩

theorem a19378 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0484.g19378 ⟨trivial, trivial, trivial⟩

theorem a19379 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19379 ⟨trivial, a19378, trivial⟩

theorem a19380 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0484.g19380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19381 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0484.g19381 ⟨a19380, a19379, a19377, trivial⟩

theorem a19382 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19382 ⟨trivial, a19381, trivial⟩

theorem a19383 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0484.g19383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19384 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19384 ⟨trivial, a19383, trivial⟩

theorem a19385 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0484.g19385 ⟨trivial, a19384, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19386 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0484.g19386 ⟨a19385, a19382, trivial, trivial, trivial, a19375, trivial⟩

theorem a19387 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0484.g19387 ⟨a19386, a19369, trivial, trivial⟩

theorem a19388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0484.g19388 ⟨trivial, trivial, trivial⟩

theorem a19389 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0484.g19389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19390 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0484.g19390 ⟨a19389, a19388, trivial⟩

theorem a19391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0484.g19391 ⟨trivial, trivial, trivial, trivial⟩

theorem a19392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0484.g19392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0484.g19393 ⟨a19392, trivial, trivial, trivial, a19391, trivial⟩

theorem a19394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0484.g19394 ⟨a19393, a19390, trivial⟩

theorem a19395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19395 ⟨trivial, a19394, trivial⟩

theorem a19396 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0484.g19396 ⟨trivial, trivial, trivial, trivial⟩

theorem a19397 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0484.g19397 ⟨trivial, a19396, trivial⟩

theorem a19398 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0484.g19398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19399 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0484.g19399 ⟨a19398, a19397, trivial, trivial, trivial, trivial, trivial⟩

theorem a19400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0485.g19400 ⟨a19399, a19395, trivial, trivial⟩

theorem a19401 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19401 ⟨trivial, a19400, trivial⟩

theorem a19402 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0485.g19402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19403 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0485.g19403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19404 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0485.g19404 ⟨a19403, trivial, trivial⟩

theorem a19405 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19405 ⟨trivial, a19404, trivial⟩

theorem a19406 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0485.g19406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0485.g19407 ⟨a19406, a19405, a19402, trivial, trivial⟩

theorem a19408 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0485.g19408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0485.g19409 ⟨a19408, trivial, trivial, trivial⟩

theorem a19410 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19410 ⟨trivial, a19409, trivial⟩

theorem a19411 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0485.g19411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19412 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0485.g19412 ⟨a19411, a19410, trivial, trivial, trivial⟩

theorem a19413 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19413 ⟨trivial, a19412, trivial⟩

theorem a19414 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0485.g19414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19415 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0485.g19415 ⟨a19414, a19413, trivial, trivial, trivial, a19407, trivial⟩

theorem a19416 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0485.g19416 ⟨a19415, a19401, a19387, trivial⟩

theorem a19417 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0485.g19417 ⟨trivial, trivial, trivial, trivial⟩

theorem a19418 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0485.g19418 ⟨trivial, trivial, a19417, trivial⟩

theorem a19419 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19419 ⟨trivial, a19418, trivial⟩

theorem a19420 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0485.g19420 ⟨a19419, a19416, trivial⟩

theorem a19421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0485.g19421 ⟨trivial, trivial, trivial⟩

theorem a19422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0485.g19422 ⟨trivial, trivial, a19421, trivial⟩

theorem a19423 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0485.g19423 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19424 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0485.g19424 ⟨a19423, trivial, trivial, trivial, trivial⟩

theorem a19425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0485.g19425 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19426 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0485.g19426 ⟨a19425, a19424, trivial⟩

theorem a19427 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19427 ⟨trivial, a19426, trivial⟩

theorem a19428 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19428 ⟨trivial, a19427, trivial⟩

theorem a19429 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0485.g19429 ⟨trivial, trivial, trivial, trivial⟩

theorem a19430 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0485.g19430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19431 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0485.g19431 ⟨a19430, trivial, trivial, trivial, trivial, a19429, trivial⟩

theorem a19432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0485.g19432 ⟨a19431, a19428, trivial⟩

theorem a19433 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19433 ⟨trivial, a19432, trivial⟩

theorem a19434 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0485.g19434 ⟨trivial, trivial, trivial⟩

theorem a19435 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0485.g19435 ⟨trivial, trivial, trivial, trivial⟩

theorem a19436 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0485.g19436 ⟨trivial, a19435, trivial⟩

theorem a19437 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0485.g19437 ⟨trivial, a19436, trivial, trivial, trivial, trivial, a19434, trivial⟩

theorem a19438 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0485.g19438 ⟨a19437, a19433, a19422, trivial, trivial⟩

theorem a19439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0485.g19439 ⟨trivial, trivial, trivial⟩

theorem a19440 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19440 ⟨trivial, a19439, trivial⟩

theorem a19441 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19441 ⟨trivial, a19440, trivial⟩

theorem a19442 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0486.g19442 ⟨trivial, a19441, trivial, trivial⟩

theorem a19443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0486.g19443 ⟨trivial, trivial, trivial⟩

theorem a19444 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19444 ⟨trivial, a19443, trivial⟩

theorem a19445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0486.g19445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19446 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0486.g19446 ⟨a19445, a19444, trivial⟩

theorem a19447 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19447 ⟨trivial, a19446, trivial⟩

theorem a19448 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0486.g19448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19449 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0486.g19449 ⟨a19448, a19447, a19442, trivial, trivial⟩

theorem a19450 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19450 ⟨trivial, a19449, trivial⟩

theorem a19451 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0486.g19451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19452 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0486.g19452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19453 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19453 ⟨trivial, a19452, trivial⟩

theorem a19454 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0486.g19454 ⟨trivial, a19453, trivial, trivial, trivial, trivial, trivial, a19451, trivial⟩

theorem a19455 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0486.g19455 ⟨a19454, a19450, trivial, trivial, a19438, trivial⟩

theorem a19456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0486.g19456 ⟨trivial, trivial, trivial, trivial⟩

theorem a19457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0486.g19457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19458 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0486.g19458 ⟨a19457, trivial, trivial⟩

theorem a19459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0486.g19459 ⟨trivial, trivial, trivial⟩

theorem a19460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0486.g19460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19461 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0486.g19461 ⟨a19460, trivial, trivial⟩

theorem a19462 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19462 ⟨trivial, a19461, trivial⟩

theorem a19463 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0486.g19463 ⟨trivial, a19462, a19459, trivial⟩

theorem a19464 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0486.g19464 ⟨trivial, trivial, trivial, trivial⟩

theorem a19465 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0486.g19465 ⟨trivial, trivial, trivial, trivial⟩

theorem a19466 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0486.g19466 ⟨trivial, trivial, a19465, trivial, trivial, trivial, a19464, trivial⟩

theorem a19467 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0486.g19467 ⟨a19466, a19463, a19458, trivial⟩

theorem a19468 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19468 ⟨trivial, a19467, trivial⟩

theorem a19469 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0486.g19469 ⟨trivial, trivial, trivial, trivial⟩

theorem a19470 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0486.g19470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19471 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19471 ⟨trivial, a19470, trivial⟩

theorem a19472 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0486.g19472 ⟨trivial, a19471, trivial, trivial, trivial, trivial, a19469, trivial⟩

theorem a19473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0486.g19473 ⟨a19472, a19468, a19456, trivial, trivial⟩

theorem a19474 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0486.g19474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19475 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0486.g19475 ⟨a19474, trivial, trivial, trivial⟩

theorem a19476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19476 ⟨trivial, a19475, trivial⟩

theorem a19477 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0486.g19477 ⟨trivial, a19476, trivial⟩

theorem a19478 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0486.g19478 ⟨trivial, trivial, trivial⟩

theorem a19479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0486.g19479 ⟨trivial, trivial, trivial⟩

theorem a19480 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0487.g19480 ⟨trivial, trivial, trivial⟩

theorem a19481 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0487.g19481 ⟨trivial, a19480, a19479, trivial⟩

theorem a19482 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0487.g19482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19483 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0487.g19483 ⟨a19482, a19481, a19478, trivial⟩

theorem a19484 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19484 ⟨trivial, a19483, trivial⟩

theorem a19485 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0487.g19485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0487.g19486 ⟨a19485, a19484, a19477, trivial, trivial⟩

theorem a19487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19487 ⟨trivial, a19486, trivial⟩

theorem a19488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0487.g19488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19489 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0487.g19489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19490 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19490 ⟨trivial, a19489, trivial⟩

theorem a19491 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0487.g19491 ⟨trivial, a19490, trivial, trivial, trivial, a19488, trivial⟩

theorem a19492 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0487.g19492 ⟨a19491, a19487, a19473, trivial⟩

theorem a19493 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19493 ⟨trivial, a19492, trivial⟩

theorem a19494 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0487.g19494 ⟨trivial, trivial, trivial, trivial⟩

theorem a19495 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0487.g19495 ⟨trivial, trivial, a19494, trivial⟩

theorem a19496 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0487.g19496 ⟨a19495, a19493, trivial⟩

theorem a19497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0487.g19497 ⟨trivial, trivial, trivial, trivial⟩

theorem a19498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0487.g19498 ⟨trivial, trivial, trivial, trivial⟩

theorem a19499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19499 ⟨trivial, a19498, trivial⟩

theorem a19500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0487.g19500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19501 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0487.g19501 ⟨a19500, a19499, trivial⟩

theorem a19502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0487.g19502 ⟨trivial, trivial, trivial, trivial⟩

theorem a19503 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0487.g19503 ⟨trivial, trivial, trivial, trivial, trivial, a19502, trivial⟩

theorem a19504 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0487.g19504 ⟨a19503, a19501, trivial⟩

theorem a19505 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19505 ⟨trivial, a19504, trivial⟩

theorem a19506 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0487.g19506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19507 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0487.g19507 ⟨a19506, a19505, a19497, trivial, trivial⟩

theorem a19508 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0487.g19508 ⟨trivial, trivial, trivial⟩

theorem a19509 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19509 ⟨trivial, a19508, trivial⟩

theorem a19510 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0487.g19510 ⟨trivial, a19509, trivial, trivial⟩

theorem a19511 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0487.g19511 ⟨trivial, trivial, trivial⟩

theorem a19512 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0487.g19512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0487.g19513 ⟨a19512, a19511, trivial⟩

theorem a19514 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19514 ⟨trivial, a19513, trivial⟩

theorem a19515 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0487.g19515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19516 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0487.g19516 ⟨a19515, a19514, a19510, trivial, trivial⟩

theorem a19517 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0487.g19517 ⟨trivial, a19516, trivial⟩

theorem a19518 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0487.g19518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19519 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0487.g19519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
