module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0984
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0985
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0986
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0987
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0245

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39360 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0984.g39360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a39359, trivial⟩

theorem a39361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0984.g39361 ⟨a39360, a39358, a39356, trivial, trivial⟩

theorem a39362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0984.g39362 ⟨trivial, trivial, trivial⟩

theorem a39363 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39363 ⟨trivial, a39362, trivial⟩

theorem a39364 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0984.g39364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39365 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0984.g39365 ⟨a39364, a39363, trivial, trivial, trivial⟩

theorem a39366 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39366 ⟨trivial, a39365, trivial⟩

theorem a39367 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39367 ⟨trivial, a39366, trivial⟩

theorem a39368 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0984.g39368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39369 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0984.g39369 ⟨a39368, trivial, trivial, trivial⟩

theorem a39370 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39370 ⟨trivial, a39369, trivial⟩

theorem a39371 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0984.g39371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39372 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0984.g39372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39373 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39373 ⟨trivial, a39372, trivial⟩

theorem a39374 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0984.g39374 ⟨trivial, a39373, trivial, trivial, trivial, trivial, trivial, a39371, trivial⟩

theorem a39375 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0984.g39375 ⟨a39374, a39370, a39367, trivial, trivial, trivial, a39361, trivial⟩

theorem a39376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0984.g39376 ⟨a39375, a39355, a39343, trivial⟩

theorem a39377 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0984.g39377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39378 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0984.g39378 ⟨a39377, trivial, trivial, trivial⟩

theorem a39379 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39379 ⟨trivial, a39378, trivial⟩

theorem a39380 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0984.g39380 ⟨a39379, a39376, trivial⟩

theorem a39381 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0984.g39381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39382 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0984.g39382 ⟨a39381, trivial, trivial, trivial⟩

theorem a39383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0984.g39383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39384 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0984.g39384 ⟨trivial, trivial, a39383, trivial⟩

theorem a39385 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0984.g39385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39386 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0984.g39386 ⟨trivial, trivial, trivial, trivial⟩

theorem a39387 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 238 Block0984.g39387 ⟨trivial, trivial, trivial, a39386, trivial, trivial, trivial, a39385, trivial⟩

theorem a39388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0984.g39388 ⟨a39387, a39384, a39382, trivial⟩

theorem a39389 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0984.g39389 ⟨trivial, trivial, trivial⟩

theorem a39390 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0984.g39390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39391 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0984.g39391 ⟨a39390, trivial, trivial, trivial⟩

theorem a39392 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0984.g39392 ⟨trivial, trivial, trivial, trivial⟩

theorem a39393 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0984.g39393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39394 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0984.g39394 ⟨a39393, trivial, trivial, trivial⟩

theorem a39395 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39395 ⟨trivial, a39394, trivial⟩

theorem a39396 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0984.g39396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39397 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0984.g39397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39398 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0984.g39398 ⟨trivial, a39397, trivial⟩

theorem a39399 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0984.g39399 ⟨trivial, a39398, trivial, trivial, trivial, trivial, trivial, a39396, trivial⟩

theorem a39400 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0985.g39400 ⟨a39399, a39395, a39392, a39391, trivial⟩

theorem a39401 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39401 ⟨trivial, a39400, trivial⟩

theorem a39402 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0985.g39402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39403 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0985.g39403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39404 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39404 ⟨trivial, a39403, trivial⟩

theorem a39405 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0985.g39405 ⟨trivial, a39404, trivial, trivial, trivial, trivial, a39402, trivial⟩

theorem a39406 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0985.g39406 ⟨a39405, a39401, a39389, trivial, trivial, a39388, trivial⟩

theorem a39407 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0985.g39407 ⟨a39406, a39380, a39335, trivial⟩

theorem a39408 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0985.g39408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39409 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0985.g39409 ⟨a39408, trivial, trivial, trivial⟩

theorem a39410 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0985.g39410 ⟨trivial, trivial, trivial, trivial⟩

theorem a39411 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39411 ⟨trivial, a39410, trivial⟩

theorem a39412 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0985.g39412 ⟨trivial, a39411, trivial, trivial⟩

theorem a39413 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0985.g39413 ⟨trivial, trivial, trivial⟩

theorem a39414 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0985.g39414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39415 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0985.g39415 ⟨a39414, a39413, trivial, trivial⟩

theorem a39416 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39416 ⟨trivial, a39415, trivial⟩

theorem a39417 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0985.g39417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39418 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39418 ⟨trivial, a39417, trivial⟩

theorem a39419 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0985.g39419 ⟨trivial, a39418, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0985.g39420 ⟨a39419, a39416, a39412, a39409, trivial⟩

theorem a39421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0985.g39421 ⟨trivial, trivial, trivial, trivial⟩

theorem a39422 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39422 ⟨trivial, a39421, trivial⟩

theorem a39423 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0985.g39423 ⟨trivial, a39422, trivial, trivial, trivial⟩

theorem a39424 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0985.g39424 ⟨trivial, trivial, trivial⟩

theorem a39425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0985.g39425 ⟨trivial, trivial, trivial, trivial⟩

theorem a39426 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39426 ⟨trivial, a39425, trivial⟩

theorem a39427 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0985.g39427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39428 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0985.g39428 ⟨a39427, a39426, a39424, trivial, trivial⟩

theorem a39429 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39429 ⟨trivial, a39428, trivial⟩

theorem a39430 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0985.g39430 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39431 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39431 ⟨trivial, a39430, trivial⟩

theorem a39432 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0985.g39432 ⟨trivial, a39431, trivial, trivial, trivial, trivial, trivial⟩

theorem a39433 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0985.g39433 ⟨a39432, a39429, trivial, a39423, trivial⟩

theorem a39434 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39434 ⟨trivial, a39433, trivial⟩

theorem a39435 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0985.g39435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39436 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39436 ⟨trivial, a39435, trivial⟩

theorem a39437 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0985.g39437 ⟨trivial, a39436, trivial, trivial, trivial, trivial⟩

theorem a39438 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0985.g39438 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39439 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0985.g39439 ⟨trivial, a39438, trivial⟩

theorem a39440 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0986.g39440 ⟨trivial, a39439, trivial, trivial, trivial, trivial⟩

theorem a39441 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39441 ⟨trivial, a39440, trivial⟩

theorem a39442 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0986.g39442 ⟨trivial, a39441, trivial, trivial, trivial, trivial, a39437, trivial⟩

theorem a39443 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0986.g39443 ⟨a39442, a39434, trivial, trivial, a39420, trivial⟩

theorem a39444 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0986.g39444 ⟨a39443, a39407, trivial⟩

theorem a39445 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39445 ⟨a39444, trivial⟩

theorem a39446 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0986.g39446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0986.g39447 ⟨a39446, trivial, trivial, trivial⟩

theorem a39448 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39448 ⟨trivial, a39447, trivial⟩

theorem a39449 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0986.g39449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39450 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0986.g39450 ⟨a39449, a39448, trivial, trivial⟩

theorem a39451 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0986.g39451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39452 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0986.g39452 ⟨a39451, a39450, trivial⟩

theorem a39453 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39453 ⟨a39452, trivial⟩

theorem a39454 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0986.g39454 ⟨a39453, a39445, trivial, trivial⟩

theorem a39455 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0986.g39455 ⟨trivial, trivial, trivial, trivial⟩

theorem a39456 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39456 ⟨a39455, trivial⟩

theorem a39457 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0986.g39457 ⟨a39456, trivial, trivial⟩

theorem a39458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0986.g39458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39459 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39459 ⟨trivial, a39458, trivial⟩

theorem a39460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39460 ⟨a39459, trivial⟩

theorem a39461 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0986.g39461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39462 ⟨trivial, a39461, trivial⟩

theorem a39463 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39463 ⟨a39462, trivial⟩

theorem a39464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0986.g39464 ⟨trivial, a39463, a39460, trivial⟩

theorem a39465 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0986.g39465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39466 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39466 ⟨trivial, a39465, trivial⟩

theorem a39467 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39467 ⟨a39466, trivial⟩

theorem a39468 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0986.g39468 ⟨trivial, a39467, trivial, trivial, trivial, trivial⟩

theorem a39469 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0986.g39469 ⟨a39468, trivial, a39464, trivial⟩

theorem a39470 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0986.g39470 ⟨a39469, trivial⟩

theorem a39471 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0986.g39471 ⟨trivial, trivial, trivial, trivial⟩

theorem a39472 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0986.g39472 ⟨trivial, trivial, trivial, trivial⟩

theorem a39473 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0986.g39473 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39474 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39474 ⟨trivial, a39473, trivial⟩

theorem a39475 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39475 ⟨trivial, a39474, trivial⟩

theorem a39476 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0986.g39476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39477 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0986.g39477 ⟨a39476, a39475, trivial, trivial, trivial, trivial, a39472, trivial⟩

theorem a39478 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0986.g39478 ⟨a39477, trivial, trivial⟩

theorem a39479 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0986.g39479 ⟨trivial, a39478, trivial⟩

theorem a39480 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0987.g39480 ⟨trivial, trivial, trivial, trivial⟩

theorem a39481 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39481 ⟨trivial, a39480, trivial⟩

theorem a39482 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0987.g39482 ⟨trivial, a39481, trivial, trivial, trivial, trivial, trivial⟩

theorem a39483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0987.g39483 ⟨a39482, a39479, a39471, trivial, trivial⟩

theorem a39484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0987.g39484 ⟨a39483, a39470, trivial⟩

theorem a39485 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0987.g39485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39486 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0987.g39486 ⟨a39485, trivial, trivial, trivial, trivial⟩

theorem a39487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0987.g39487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0987.g39488 ⟨trivial, trivial, trivial, trivial, trivial, a39487, trivial⟩

theorem a39489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0987.g39489 ⟨a39488, a39486, trivial⟩

theorem a39490 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0987.g39490 ⟨trivial, trivial, trivial, trivial⟩

theorem a39491 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0987.g39491 ⟨a39490, trivial, trivial⟩

theorem a39492 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0987.g39492 ⟨trivial, trivial, trivial, trivial⟩

theorem a39493 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39493 ⟨trivial, a39492, trivial⟩

theorem a39494 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39494 ⟨trivial, a39493, trivial⟩

theorem a39495 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0987.g39495 ⟨trivial, trivial, trivial⟩

theorem a39496 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0987.g39496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a39495, trivial⟩

theorem a39497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0987.g39497 ⟨a39496, a39494, trivial, trivial, trivial, trivial⟩

theorem a39498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0987.g39498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39499 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0987.g39499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39500 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39500 ⟨trivial, a39499, trivial⟩

theorem a39501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0987.g39501 ⟨trivial, a39500, trivial, trivial, trivial, trivial, a39498, trivial⟩

theorem a39502 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0987.g39502 ⟨a39501, a39497, trivial⟩

theorem a39503 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39503 ⟨trivial, a39502, trivial⟩

theorem a39504 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0987.g39504 ⟨trivial, trivial, trivial, trivial⟩

theorem a39505 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0987.g39505 ⟨a39504, a39503, trivial⟩

theorem a39506 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0987.g39506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39507 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0987.g39507 ⟨trivial, trivial, a39506, trivial⟩

theorem a39508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0987.g39508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0987.g39509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39510 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39510 ⟨trivial, a39509, trivial⟩

theorem a39511 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0987.g39511 ⟨trivial, a39510, a39508, trivial⟩

theorem a39512 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39512 ⟨trivial, a39511, trivial⟩

theorem a39513 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39513 ⟨trivial, a39512, trivial⟩

theorem a39514 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0987.g39514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39515 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39515 ⟨trivial, a39514, trivial⟩

theorem a39516 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0987.g39516 ⟨trivial, a39515, trivial⟩

theorem a39517 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0987.g39517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39518 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0987.g39518 ⟨a39517, a39516, a39513, trivial, trivial, trivial, trivial, a39507, trivial⟩

theorem a39519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0987.g39519 ⟨a39518, a39505, a39491, trivial, trivial, a39489, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
