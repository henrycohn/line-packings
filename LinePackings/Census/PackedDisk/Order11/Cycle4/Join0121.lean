module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0484
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0485
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0486
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0487
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0120

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a19360 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0484.g19360 ⟨a19359, trivial, trivial⟩

theorem a19361 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0484.g19361 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19362 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0484.g19362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19363 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0484.g19363 ⟨a19362, trivial, a19361, trivial⟩

theorem a19364 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0484.g19364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19365 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0484.g19365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19364, trivial⟩

theorem a19366 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0484.g19366 ⟨a19365, trivial, trivial, trivial, a19363, trivial⟩

theorem a19367 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0484.g19367 ⟨a19366, a19360, a19358, trivial⟩

theorem a19368 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0484.g19368 ⟨trivial, trivial, trivial, trivial⟩

theorem a19369 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0484.g19369 ⟨trivial, a19368, trivial⟩

theorem a19370 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0484.g19370 ⟨a19369, a19367, trivial⟩

theorem a19371 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0484.g19371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19372 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0484.g19372 ⟨a19371, trivial, trivial, trivial⟩

theorem a19373 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0484.g19373 ⟨trivial, trivial, a19372, trivial⟩

theorem a19374 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0484.g19374 ⟨trivial, trivial, trivial⟩

theorem a19375 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0484.g19375 ⟨trivial, trivial, trivial, trivial⟩

theorem a19376 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0484.g19376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19375, trivial⟩

theorem a19377 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0484.g19377 ⟨a19376, a19374, a19373, trivial⟩

theorem a19378 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0484.g19378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19379 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0484.g19379 ⟨a19378, trivial, trivial, trivial, trivial⟩

theorem a19380 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0484.g19380 ⟨trivial, trivial, a19379, trivial⟩

theorem a19381 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0484.g19381 ⟨trivial, trivial, trivial, trivial⟩

theorem a19382 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0484.g19382 ⟨trivial, trivial, trivial, trivial⟩

theorem a19383 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0484.g19383 ⟨trivial, a19382, trivial⟩

theorem a19384 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0484.g19384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19385 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0484.g19385 ⟨trivial, trivial, a19384, trivial⟩

theorem a19386 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0484.g19386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19385, trivial⟩

theorem a19387 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0484.g19387 ⟨a19386, a19383, a19381, a19380, trivial⟩

theorem a19388 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0484.g19388 ⟨trivial, a19387, trivial⟩

theorem a19389 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0484.g19389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19390 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0484.g19390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19391 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0484.g19391 ⟨trivial, a19390, trivial⟩

theorem a19392 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0484.g19392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19393 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0484.g19393 ⟨a19392, a19391, trivial, trivial, trivial, trivial, trivial, a19389, trivial⟩

theorem a19394 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0484.g19394 ⟨a19393, a19388, trivial, trivial, trivial, trivial, a19377, trivial⟩

theorem a19395 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0484.g19395 ⟨a19394, a19370, trivial, trivial⟩

theorem a19396 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0484.g19396 ⟨trivial, trivial, trivial, trivial⟩

theorem a19397 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0484.g19397 ⟨trivial, a19396, trivial⟩

theorem a19398 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0484.g19398 ⟨a19397, a19395, trivial⟩

theorem a19399 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0484.g19399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19400 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0485.g19400 ⟨a19399, trivial, trivial, trivial, trivial⟩

theorem a19401 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0485.g19401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19402 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0485.g19402 ⟨a19401, trivial, a19400, trivial⟩

theorem a19403 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0485.g19403 ⟨trivial, trivial, trivial⟩

theorem a19404 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0485.g19404 ⟨trivial, a19403, a19402, trivial⟩

theorem a19405 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19405 ⟨trivial, a19404, trivial⟩

theorem a19406 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0485.g19406 ⟨trivial, trivial, trivial, trivial⟩

theorem a19407 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0485.g19407 ⟨trivial, trivial, a19406, trivial⟩

theorem a19408 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0485.g19408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19409 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0485.g19409 ⟨trivial, trivial, a19408, trivial⟩

theorem a19410 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0485.g19410 ⟨trivial, trivial, trivial, a19409, trivial⟩

theorem a19411 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19411 ⟨trivial, a19410, trivial⟩

theorem a19412 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0485.g19412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19413 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0485.g19413 ⟨a19412, a19411, trivial, trivial, trivial, trivial, trivial, a19407, trivial⟩

theorem a19414 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0485.g19414 ⟨a19413, a19405, trivial, trivial⟩

theorem a19415 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0485.g19415 ⟨trivial, trivial, trivial⟩

theorem a19416 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0485.g19416 ⟨trivial, a19415, trivial, trivial, trivial⟩

theorem a19417 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19417 ⟨trivial, a19416, trivial⟩

theorem a19418 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0485.g19418 ⟨trivial, a19417, trivial, trivial⟩

theorem a19419 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0485.g19419 ⟨trivial, trivial, trivial, trivial⟩

theorem a19420 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0485.g19420 ⟨trivial, trivial, a19419, trivial⟩

theorem a19421 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0485.g19421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19422 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0485.g19422 ⟨a19421, trivial, trivial, trivial, trivial⟩

theorem a19423 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0485.g19423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19424 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0485.g19424 ⟨a19423, trivial, trivial, a19422, trivial⟩

theorem a19425 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0485.g19425 ⟨trivial, trivial, trivial⟩

theorem a19426 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0485.g19426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19427 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0485.g19427 ⟨trivial, trivial, trivial, a19426, trivial⟩

theorem a19428 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0485.g19428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19429 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19429 ⟨trivial, a19428, trivial⟩

theorem a19430 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0485.g19430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19431 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0485.g19431 ⟨a19430, a19429, trivial, trivial, trivial, trivial, a19427, trivial⟩

theorem a19432 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0485.g19432 ⟨a19431, a19425, a19424, trivial⟩

theorem a19433 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19433 ⟨trivial, a19432, trivial⟩

theorem a19434 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0485.g19434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19435 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0485.g19435 ⟨trivial, trivial, a19434, trivial⟩

theorem a19436 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0485.g19436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19437 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0485.g19437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19438 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0485.g19438 ⟨trivial, a19437, trivial⟩

theorem a19439 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0485.g19439 ⟨trivial, a19438, trivial, a19436, trivial⟩

theorem a19440 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19440 ⟨trivial, a19439, trivial⟩

theorem a19441 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0486.g19441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19442 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0486.g19442 ⟨a19441, a19440, trivial, trivial, trivial, trivial, trivial, a19435, trivial⟩

theorem a19443 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0486.g19443 ⟨a19442, a19433, a19420, trivial, trivial⟩

theorem a19444 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0486.g19444 ⟨trivial, trivial, trivial⟩

theorem a19445 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0486.g19445 ⟨a19444, a19443, trivial⟩

theorem a19446 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0486.g19446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19447 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0486.g19447 ⟨trivial, trivial, trivial, a19446, trivial⟩

theorem a19448 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0486.g19448 ⟨trivial, trivial, a19447, trivial⟩

theorem a19449 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19449 ⟨trivial, a19448, trivial⟩

theorem a19450 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0486.g19450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19451 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0486.g19451 ⟨a19450, a19449, trivial, trivial, trivial⟩

theorem a19452 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0486.g19452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19453 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0486.g19453 ⟨trivial, trivial, trivial, a19452, trivial⟩

theorem a19454 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19454 ⟨trivial, a19453, trivial⟩

theorem a19455 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0486.g19455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19456 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0486.g19456 ⟨a19455, a19454, trivial, trivial, trivial, trivial⟩

theorem a19457 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19457 ⟨trivial, a19456, trivial⟩

theorem a19458 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0486.g19458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19459 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0486.g19459 ⟨a19458, trivial⟩

theorem a19460 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0486.g19460 ⟨a19459, trivial, trivial, trivial, trivial, trivial⟩

theorem a19461 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0486.g19461 ⟨a19460, a19457, trivial, trivial, trivial, a19451, trivial⟩

theorem a19462 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0486.g19462 ⟨a19461, a19445, trivial, a19418, trivial, a19414, trivial⟩

theorem a19463 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0486.g19463 ⟨a19462, a19398, trivial, trivial⟩

theorem a19464 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0486.g19464 ⟨a19463, a19350, trivial⟩

theorem a19465 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0486.g19465 ⟨trivial, trivial, trivial, trivial⟩

theorem a19466 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19466 ⟨trivial, a19465, trivial⟩

theorem a19467 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0486.g19467 ⟨trivial, trivial, trivial, trivial⟩

theorem a19468 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19468 ⟨trivial, a19467, trivial⟩

theorem a19469 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0486.g19469 ⟨trivial, a19468, trivial, trivial⟩

theorem a19470 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0486.g19470 ⟨trivial, trivial, trivial, trivial⟩

theorem a19471 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19471 ⟨trivial, a19470, trivial⟩

theorem a19472 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0486.g19472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19473 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0486.g19473 ⟨a19472, a19471, trivial, trivial, trivial⟩

theorem a19474 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0486.g19474 ⟨trivial, trivial, a19473, trivial⟩

theorem a19475 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0486.g19475 ⟨trivial, trivial, trivial⟩

theorem a19476 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0486.g19476 ⟨trivial, a19475, a19474, trivial⟩

theorem a19477 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0486.g19477 ⟨trivial, a19476, trivial⟩

theorem a19478 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0486.g19478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19479 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0486.g19479 ⟨a19478, trivial⟩

theorem a19480 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0487.g19480 ⟨trivial, trivial, trivial, a19479, trivial⟩

theorem a19481 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0487.g19481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19482 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0487.g19482 ⟨trivial, trivial, a19481, trivial⟩

theorem a19483 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0487.g19483 ⟨trivial, trivial, trivial, a19482, trivial⟩

theorem a19484 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19484 ⟨trivial, a19483, trivial⟩

theorem a19485 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0487.g19485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19486 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0487.g19486 ⟨a19485, a19484, trivial, trivial, trivial, trivial, trivial, a19480, trivial⟩

theorem a19487 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0487.g19487 ⟨a19486, a19477, a19469, a19466, trivial, trivial, trivial⟩

theorem a19488 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0487.g19488 ⟨a19487, trivial, trivial⟩

theorem a19489 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0487.g19489 ⟨trivial, trivial, trivial, trivial⟩

theorem a19490 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0487.g19490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19491 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19491 ⟨trivial, a19490, trivial⟩

theorem a19492 : GoodAt (mkPar 11 4) tab11 [7, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0487.g19492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19493 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0487.g19493 ⟨a19492, a19491, trivial, trivial, trivial, trivial, trivial, a19489, trivial⟩

theorem a19494 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0487.g19494 ⟨a19493, trivial, trivial⟩

theorem a19495 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0487.g19495 ⟨trivial, trivial, trivial, trivial⟩

theorem a19496 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19496 ⟨trivial, a19495, trivial⟩

theorem a19497 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0487.g19497 ⟨trivial, a19496, trivial, trivial⟩

theorem a19498 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0487.g19498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19499 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0487.g19499 ⟨a19498, trivial, trivial, trivial⟩

theorem a19500 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0487.g19500 ⟨trivial, trivial, a19499, trivial⟩

theorem a19501 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0487.g19501 ⟨trivial, trivial, trivial⟩

theorem a19502 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0487.g19502 ⟨trivial, a19501, a19500, trivial⟩

theorem a19503 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19503 ⟨trivial, a19502, trivial⟩

theorem a19504 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0487.g19504 ⟨trivial, trivial, trivial, trivial⟩

theorem a19505 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0487.g19505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19506 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19506 ⟨trivial, a19505, trivial⟩

theorem a19507 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0487.g19507 ⟨trivial, a19506, trivial, trivial, trivial, trivial, trivial, a19504, trivial⟩

theorem a19508 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0487.g19508 ⟨a19507, a19503, trivial, trivial⟩

theorem a19509 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19509 ⟨trivial, a19508, trivial⟩

theorem a19510 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0487.g19510 ⟨trivial, trivial, trivial, trivial⟩

theorem a19511 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0487.g19511 ⟨trivial, trivial, trivial, trivial⟩

theorem a19512 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0487.g19512 ⟨trivial, trivial, a19511, trivial⟩

theorem a19513 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19513 ⟨trivial, a19512, trivial⟩

theorem a19514 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0487.g19514 ⟨trivial, a19513, trivial, trivial, trivial⟩

theorem a19515 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0487.g19515 ⟨trivial, a19514, trivial⟩

theorem a19516 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0487.g19516 ⟨trivial, a19515, trivial, trivial, trivial, trivial, trivial, trivial, a19510, trivial⟩

theorem a19517 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0487.g19517 ⟨a19516, a19509, a19497, trivial, a19494, trivial⟩

theorem a19518 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0487.g19518 ⟨a19517, a19488, trivial⟩

theorem a19519 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0487.g19519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
