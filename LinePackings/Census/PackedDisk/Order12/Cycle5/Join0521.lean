module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2084
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2085
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2086
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2087
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0520

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83360 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83360 ⟨trivial, a83359, trivial⟩

theorem a83361 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2084.g83361 ⟨trivial, trivial, a83360, trivial⟩

theorem a83362 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83362 ⟨trivial, a83361, trivial⟩

theorem a83363 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2084.g83363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83364 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2084.g83364 ⟨a83363, a83362, trivial, a83355, trivial, trivial, a83354, trivial⟩

theorem a83365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2084.g83365 ⟨a83364, a83353, trivial, trivial⟩

theorem a83366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2084.g83366 ⟨trivial, trivial, trivial⟩

theorem a83367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83367 ⟨trivial, a83366, trivial⟩

theorem a83368 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83368 ⟨trivial, a83367, trivial⟩

theorem a83369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2084.g83369 ⟨trivial, trivial, trivial⟩

theorem a83370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2084.g83370 ⟨trivial, trivial, a83369, trivial⟩

theorem a83371 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2084.g83371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83372 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2084.g83372 ⟨a83371, trivial, trivial, trivial, a83370, trivial⟩

theorem a83373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2084.g83373 ⟨a83372, a83368, trivial⟩

theorem a83374 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83374 ⟨trivial, a83373, trivial⟩

theorem a83375 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2084.g83375 ⟨trivial, trivial, trivial⟩

theorem a83376 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83376 ⟨trivial, a83375, trivial⟩

theorem a83377 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2084.g83377 ⟨trivial, trivial, a83376, trivial⟩

theorem a83378 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83378 ⟨trivial, a83377, trivial⟩

theorem a83379 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2084.g83379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83380 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2084.g83380 ⟨a83379, a83378, trivial, trivial, trivial, trivial, trivial⟩

theorem a83381 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2084.g83381 ⟨a83380, a83374, trivial, trivial⟩

theorem a83382 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83382 ⟨trivial, a83381, trivial⟩

theorem a83383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2084.g83383 ⟨trivial, trivial, trivial, trivial⟩

theorem a83384 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83384 ⟨trivial, a83383, trivial⟩

theorem a83385 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2084.g83385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83386 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2084.g83386 ⟨a83385, a83384, trivial, trivial, trivial⟩

theorem a83387 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2084.g83387 ⟨trivial, trivial, trivial, trivial⟩

theorem a83388 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83388 ⟨trivial, a83387, trivial⟩

theorem a83389 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2084.g83389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83390 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2084.g83390 ⟨a83389, a83388, trivial, trivial, trivial⟩

theorem a83391 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83391 ⟨trivial, a83390, trivial⟩

theorem a83392 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2084.g83392 ⟨trivial, trivial, trivial⟩

theorem a83393 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2084.g83393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83394 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2084.g83394 ⟨trivial, a83393, trivial⟩

theorem a83395 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 367 Block2084.g83395 ⟨trivial, a83394, trivial, trivial, a83392, trivial, trivial, trivial, trivial, trivial⟩

theorem a83396 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2084.g83396 ⟨a83395, a83391, trivial, trivial, trivial, trivial, trivial, a83386, trivial⟩

theorem a83397 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2084.g83397 ⟨a83396, a83382, trivial, trivial, trivial, a83365, trivial⟩

theorem a83398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2084.g83398 ⟨a83397, a83339, a83318, trivial⟩

theorem a83399 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2084.g83399 ⟨trivial, trivial, trivial, trivial⟩

theorem a83400 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2085.g83400 ⟨a83399, trivial⟩

theorem a83401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2085.g83401 ⟨trivial, a83400, trivial, trivial, trivial⟩

theorem a83402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2085.g83402 ⟨a83401, trivial, trivial⟩

theorem a83403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83403 ⟨trivial, a83402, trivial⟩

theorem a83404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83404 ⟨trivial, a83403, trivial⟩

theorem a83405 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2085.g83405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2085.g83406 ⟨a83405, trivial, trivial, trivial, trivial⟩

theorem a83407 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2085.g83407 ⟨a83406, a83404, trivial⟩

theorem a83408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83408 ⟨trivial, trivial, trivial⟩

theorem a83409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2085.g83409 ⟨trivial, trivial, a83408, trivial⟩

theorem a83410 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83410 ⟨trivial, trivial, trivial⟩

theorem a83411 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83411 ⟨trivial, a83410, trivial⟩

theorem a83412 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2085.g83412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83413 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2085.g83413 ⟨a83412, a83411, trivial, trivial, a83409, trivial⟩

theorem a83414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2085.g83414 ⟨a83413, a83407, trivial⟩

theorem a83415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83415 ⟨trivial, trivial, trivial⟩

theorem a83416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83416 ⟨trivial, a83415, trivial⟩

theorem a83417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83417 ⟨trivial, trivial, trivial⟩

theorem a83418 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2085.g83418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2085.g83419 ⟨a83418, trivial, trivial, trivial, a83417, trivial⟩

theorem a83420 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2085.g83420 ⟨a83419, a83416, trivial⟩

theorem a83421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83421 ⟨trivial, trivial, trivial⟩

theorem a83422 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83422 ⟨trivial, a83421, trivial⟩

theorem a83423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2085.g83423 ⟨trivial, a83422, trivial, trivial⟩

theorem a83424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83424 ⟨trivial, trivial, trivial⟩

theorem a83425 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83425 ⟨trivial, a83424, trivial⟩

theorem a83426 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2085.g83426 ⟨trivial, a83425, trivial, trivial⟩

theorem a83427 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83427 ⟨trivial, a83426, trivial⟩

theorem a83428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2085.g83428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83429 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2085.g83429 ⟨a83428, a83427, trivial, trivial, a83423, trivial⟩

theorem a83430 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2085.g83430 ⟨a83429, a83420, trivial⟩

theorem a83431 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83431 ⟨trivial, a83430, trivial⟩

theorem a83432 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83432 ⟨trivial, trivial, trivial⟩

theorem a83433 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2085.g83433 ⟨trivial, trivial, a83432, trivial⟩

theorem a83434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83434 ⟨trivial, trivial, trivial⟩

theorem a83435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83435 ⟨trivial, a83434, trivial⟩

theorem a83436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2085.g83436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83437 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2085.g83437 ⟨a83436, a83435, trivial, trivial⟩

theorem a83438 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2085.g83438 ⟨trivial, trivial, trivial⟩

theorem a83439 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2085.g83439 ⟨trivial, a83438, trivial⟩

theorem a83440 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2086.g83440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2086.g83441 ⟨a83440, a83439, trivial, trivial⟩

theorem a83442 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83442 ⟨trivial, a83441, trivial⟩

theorem a83443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2086.g83443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83444 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2086.g83444 ⟨trivial, trivial, trivial, trivial, trivial, a83443, trivial⟩

theorem a83445 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2086.g83445 ⟨a83444, a83442, a83437, trivial⟩

theorem a83446 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83446 ⟨trivial, a83445, trivial⟩

theorem a83447 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2086.g83447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2086.g83448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83449 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83449 ⟨trivial, a83448, trivial⟩

theorem a83450 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2086.g83450 ⟨trivial, a83449, trivial, trivial, trivial⟩

theorem a83451 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83451 ⟨trivial, a83450, trivial⟩

theorem a83452 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2086.g83452 ⟨trivial, a83451, trivial, trivial, trivial, trivial, a83447, trivial⟩

theorem a83453 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2086.g83453 ⟨a83452, a83446, trivial, trivial, trivial, trivial, a83433, trivial⟩

theorem a83454 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2086.g83454 ⟨a83453, a83431, trivial, trivial, a83414, trivial⟩

theorem a83455 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2086.g83455 ⟨a83454, trivial, trivial⟩

theorem a83456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2086.g83456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2086.g83457 ⟨a83456, trivial, trivial⟩

theorem a83458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2086.g83458 ⟨trivial, trivial, trivial, trivial⟩

theorem a83459 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2086.g83459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2086.g83460 ⟨a83459, trivial, trivial, trivial, a83458, trivial⟩

theorem a83461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2086.g83461 ⟨a83460, a83457, trivial⟩

theorem a83462 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83462 ⟨trivial, a83461, trivial⟩

theorem a83463 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2086.g83463 ⟨trivial, trivial, trivial, trivial⟩

theorem a83464 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83464 ⟨trivial, a83463, trivial⟩

theorem a83465 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2086.g83465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83466 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2086.g83466 ⟨a83465, a83464, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2086.g83467 ⟨a83466, a83462, trivial, trivial⟩

theorem a83468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2086.g83468 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83469 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2086.g83469 ⟨a83468, trivial, trivial⟩

theorem a83470 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2086.g83470 ⟨trivial, trivial, trivial, trivial⟩

theorem a83471 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2086.g83471 ⟨trivial, trivial, trivial⟩

theorem a83472 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2086.g83472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83473 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2086.g83473 ⟨a83472, a83471, trivial, trivial, a83470, trivial⟩

theorem a83474 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2086.g83474 ⟨a83473, a83469, trivial⟩

theorem a83475 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83475 ⟨trivial, a83474, trivial⟩

theorem a83476 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2086.g83476 ⟨trivial, trivial, trivial, trivial⟩

theorem a83477 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2086.g83477 ⟨trivial, trivial, a83476, trivial⟩

theorem a83478 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2086.g83478 ⟨trivial, a83477, trivial⟩

theorem a83479 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2086.g83479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83480 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2087.g83480 ⟨a83479, a83478, trivial, trivial, trivial, trivial, trivial⟩

theorem a83481 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2087.g83481 ⟨a83480, a83475, trivial, trivial⟩

theorem a83482 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83482 ⟨trivial, a83481, trivial⟩

theorem a83483 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2087.g83483 ⟨trivial, trivial, trivial, trivial⟩

theorem a83484 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83484 ⟨trivial, a83483, trivial⟩

theorem a83485 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2087.g83485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83486 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2087.g83486 ⟨a83485, a83484, trivial, trivial, trivial⟩

theorem a83487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2087.g83487 ⟨trivial, trivial, trivial, trivial⟩

theorem a83488 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83488 ⟨trivial, a83487, trivial⟩

theorem a83489 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2087.g83489 ⟨trivial, a83488, trivial, trivial, trivial⟩

theorem a83490 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83490 ⟨trivial, a83489, trivial⟩

theorem a83491 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2087.g83491 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83492 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83492 ⟨trivial, a83491, trivial⟩

theorem a83493 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2087.g83493 ⟨trivial, a83492, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83494 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2087.g83494 ⟨a83493, a83490, trivial, trivial, trivial, trivial, a83486, trivial⟩

theorem a83495 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2087.g83495 ⟨a83494, a83482, trivial, trivial, a83467, trivial⟩

theorem a83496 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2087.g83496 ⟨a83495, a83455, trivial⟩

theorem a83497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2087.g83497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83498 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2087.g83498 ⟨a83497, trivial, trivial⟩

theorem a83499 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2087.g83499 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83500 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2087.g83500 ⟨a83499, a83498, trivial⟩

theorem a83501 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83501 ⟨trivial, a83500, trivial⟩

theorem a83502 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2087.g83502 ⟨a83501, a83496, trivial⟩

theorem a83503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2087.g83503 ⟨trivial, trivial, trivial⟩

theorem a83504 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2087.g83504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83505 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2087.g83505 ⟨a83504, trivial⟩

theorem a83506 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2087.g83506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83507 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2087.g83507 ⟨a83506, trivial⟩

theorem a83508 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2087.g83508 ⟨a83507, a83505, trivial, trivial, trivial⟩

theorem a83509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2087.g83509 ⟨a83508, a83503, trivial, trivial⟩

theorem a83510 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2087.g83510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83511 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2087.g83511 ⟨a83510, trivial⟩

theorem a83512 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2087.g83512 ⟨trivial, a83511, trivial⟩

theorem a83513 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2087.g83513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83514 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2087.g83514 ⟨a83513, trivial⟩

theorem a83515 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2087.g83515 ⟨trivial, a83514, trivial, trivial, trivial, trivial⟩

theorem a83516 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2087.g83516 ⟨a83515, a83512, trivial, trivial, trivial⟩

theorem a83517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2087.g83517 ⟨a83516, a83509, trivial⟩

theorem a83518 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2087.g83518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83519 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2087.g83519 ⟨a83518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
