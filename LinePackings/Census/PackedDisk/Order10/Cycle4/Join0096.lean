module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0384
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0385
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0386
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0387
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0095

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15360 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15360 ⟨trivial, a15359, trivial⟩

theorem a15361 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15362 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0384.g15362 ⟨a15361, a15360, trivial, trivial, a15358, trivial⟩

theorem a15363 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15363 ⟨a15362, a15354, trivial⟩

theorem a15364 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15364 ⟨trivial, trivial, trivial⟩

theorem a15365 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15365 ⟨trivial, a15364, trivial⟩

theorem a15366 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15366 ⟨a15365, a15363, trivial⟩

theorem a15367 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15367 ⟨a15366, a15340, trivial⟩

theorem a15368 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15368 ⟨trivial, trivial, trivial⟩

theorem a15369 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0384.g15369 ⟨trivial, trivial, trivial, a15368, trivial⟩

theorem a15370 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0384.g15370 ⟨a15369, trivial, trivial, trivial⟩

theorem a15371 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0384.g15371 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15372 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15372 ⟨trivial, a15371, trivial⟩

theorem a15373 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0384.g15373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15374 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0384.g15374 ⟨a15373, a15372, trivial, trivial, trivial⟩

theorem a15375 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0384.g15375 ⟨a15374, trivial, a15370, trivial⟩

theorem a15376 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15376 ⟨trivial, trivial, trivial⟩

theorem a15377 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15377 ⟨trivial, a15376, trivial⟩

theorem a15378 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0384.g15378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15379 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0384.g15379 ⟨a15378, a15377, trivial, trivial, trivial, trivial⟩

theorem a15380 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0384.g15380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15381 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0384.g15381 ⟨a15380, trivial, a15379, trivial⟩

theorem a15382 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0384.g15382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15383 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15383 ⟨trivial, a15382, trivial⟩

theorem a15384 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15384 ⟨trivial, a15383, trivial⟩

theorem a15385 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15386 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0384.g15386 ⟨trivial, trivial, trivial, a15385, trivial⟩

theorem a15387 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0384.g15387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15388 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15388 ⟨trivial, a15387, trivial⟩

theorem a15389 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0384.g15389 ⟨trivial, a15388, trivial, trivial, trivial, a15386, trivial⟩

theorem a15390 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0384.g15390 ⟨a15389, a15384, trivial, trivial, a15381, trivial⟩

theorem a15391 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15391 ⟨a15390, a15375, trivial⟩

theorem a15392 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0384.g15392 ⟨trivial, trivial, trivial, trivial⟩

theorem a15393 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0384.g15393 ⟨trivial, trivial, trivial, trivial⟩

theorem a15394 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15394 ⟨trivial, a15393, trivial⟩

theorem a15395 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0384.g15395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15396 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15396 ⟨trivial, a15395, trivial⟩

theorem a15397 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0384.g15397 ⟨trivial, a15396, trivial, trivial, trivial, trivial, trivial⟩

theorem a15398 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0384.g15398 ⟨a15397, a15394, a15392, trivial⟩

theorem a15399 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15399 ⟨trivial, trivial, trivial⟩

theorem a15400 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15400 ⟨trivial, a15399, trivial⟩

theorem a15401 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0385.g15401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15402 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15402 ⟨trivial, a15401, trivial⟩

theorem a15403 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0385.g15403 ⟨trivial, a15402, trivial, trivial, trivial⟩

theorem a15404 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15404 ⟨trivial, trivial, trivial, trivial⟩

theorem a15405 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15405 ⟨trivial, a15404, trivial⟩

theorem a15406 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0385.g15406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15407 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0385.g15407 ⟨a15406, a15405, trivial, trivial, trivial, trivial, a15403, trivial⟩

theorem a15408 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0385.g15408 ⟨a15407, a15400, trivial, trivial, a15398, trivial⟩

theorem a15409 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15409 ⟨a15408, a15391, trivial⟩

theorem a15410 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15410 ⟨trivial, trivial, trivial⟩

theorem a15411 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15411 ⟨trivial, a15410, trivial⟩

theorem a15412 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15412 ⟨trivial, a15411, trivial⟩

theorem a15413 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15413 ⟨a15412, a15409, trivial⟩

theorem a15414 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15414 ⟨trivial, trivial, trivial⟩

theorem a15415 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15416 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0385.g15416 ⟨a15415, a15414, trivial, trivial, trivial⟩

theorem a15417 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15418 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0385.g15418 ⟨a15417, trivial, a15416, trivial⟩

theorem a15419 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15420 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15420 ⟨a15419, a15418, trivial⟩

theorem a15421 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0385.g15421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15422 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15422 ⟨a15421, a15420, trivial⟩

theorem a15423 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15423 ⟨trivial, trivial, trivial, trivial⟩

theorem a15424 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0385.g15424 ⟨trivial, trivial, trivial, a15423, trivial⟩

theorem a15425 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15425 ⟨trivial, trivial, trivial⟩

theorem a15426 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15426 ⟨trivial, a15425, trivial⟩

theorem a15427 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0385.g15427 ⟨trivial, trivial, a15426, trivial⟩

theorem a15428 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0385.g15428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15429 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0385.g15429 ⟨trivial, trivial, a15428, trivial⟩

theorem a15430 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0385.g15430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15431 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0385.g15431 ⟨trivial, trivial, a15430, trivial⟩

theorem a15432 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0385.g15432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15433 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15433 ⟨trivial, a15432, trivial⟩

theorem a15434 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0385.g15434 ⟨trivial, a15433, trivial, trivial, trivial, a15431, trivial⟩

theorem a15435 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15435 ⟨a15434, a15429, trivial⟩

theorem a15436 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15436 ⟨trivial, trivial, trivial⟩

theorem a15437 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15437 ⟨trivial, a15436, trivial⟩

theorem a15438 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15438 ⟨trivial, trivial, trivial, trivial⟩

theorem a15439 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15439 ⟨trivial, trivial, trivial, trivial⟩

theorem a15440 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15440 ⟨trivial, a15439, trivial⟩

theorem a15441 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0386.g15441 ⟨trivial, a15440, trivial, trivial, trivial, a15438, trivial⟩

theorem a15442 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0386.g15442 ⟨a15441, a15437, a15435, trivial⟩

theorem a15443 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15443 ⟨trivial, a15442, trivial⟩

theorem a15444 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0386.g15444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15445 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15445 ⟨trivial, trivial, a15444, trivial⟩

theorem a15446 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15446 ⟨trivial, a15445, trivial⟩

theorem a15447 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15447 ⟨trivial, trivial, a15446, trivial⟩

theorem a15448 : GoodAt (mkPar 10 4) tab10 [2, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0386.g15448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15449 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15449 ⟨trivial, trivial, trivial, trivial⟩

theorem a15450 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15450 ⟨trivial, trivial, a15449, trivial⟩

theorem a15451 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15451 ⟨trivial, trivial, trivial, trivial⟩

theorem a15452 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15452 ⟨trivial, trivial, trivial, trivial⟩

theorem a15453 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15453 ⟨trivial, a15452, trivial⟩

theorem a15454 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0386.g15454 ⟨trivial, a15453, trivial, a15451, trivial⟩

theorem a15455 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15455 ⟨trivial, a15454, trivial⟩

theorem a15456 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0386.g15456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15457 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 10 Block0386.g15457 ⟨a15456, a15455, a15450, trivial, a15448, trivial, a15447, trivial⟩

theorem a15458 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block0386.g15458 ⟨a15457, a15443, a15427, a15424, trivial, a15422, trivial⟩

theorem a15459 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0386.g15459 ⟨a15458, a15413, trivial, trivial⟩

theorem a15460 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0386.g15460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15461 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block0386.g15461 ⟨a15460, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15462 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0386.g15462 ⟨a15461, trivial, trivial⟩

theorem a15463 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15463 ⟨trivial, trivial, a15462, trivial⟩

theorem a15464 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0386.g15464 ⟨trivial, trivial, trivial⟩

theorem a15465 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0386.g15465 ⟨trivial, trivial, trivial, a15464, trivial⟩

theorem a15466 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0386.g15466 ⟨a15465, trivial, trivial⟩

theorem a15467 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15467 ⟨trivial, trivial, trivial, trivial⟩

theorem a15468 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0386.g15468 ⟨a15467, a15466, trivial⟩

theorem a15469 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0386.g15469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15470 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0386.g15470 ⟨a15469, trivial, trivial, trivial, trivial⟩

theorem a15471 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0386.g15471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15472 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0386.g15472 ⟨a15471, a15470, trivial⟩

theorem a15473 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15473 ⟨trivial, trivial, trivial, trivial⟩

theorem a15474 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15474 ⟨trivial, a15473, trivial⟩

theorem a15475 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15475 ⟨trivial, a15474, trivial⟩

theorem a15476 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0386.g15476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15477 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15477 ⟨trivial, trivial, a15476, trivial⟩

theorem a15478 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0386.g15478 ⟨trivial, trivial, trivial, trivial, trivial, a15477, trivial⟩

theorem a15479 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0386.g15479 ⟨a15478, a15475, trivial, trivial, a15472, trivial⟩

theorem a15480 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15480 ⟨a15479, a15468, trivial⟩

theorem a15481 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15481 ⟨trivial, trivial, trivial⟩

theorem a15482 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15482 ⟨trivial, a15481, trivial⟩

theorem a15483 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0387.g15483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15484 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0387.g15484 ⟨a15483, a15482, trivial, trivial⟩

theorem a15485 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0387.g15485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15486 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0387.g15486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15485, trivial⟩

theorem a15487 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0387.g15487 ⟨a15486, trivial, trivial, trivial, a15484, trivial⟩

theorem a15488 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15488 ⟨a15487, a15480, trivial⟩

theorem a15489 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15489 ⟨trivial, a15488, trivial⟩

theorem a15490 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0387.g15490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15491 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0387.g15491 ⟨a15490, trivial, trivial⟩

theorem a15492 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0387.g15492 ⟨a15491, trivial⟩

theorem a15493 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0387.g15493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15494 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0387.g15494 ⟨a15493, trivial⟩

theorem a15495 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0387.g15495 ⟨trivial, trivial, trivial, trivial, a15494, trivial⟩

theorem a15496 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15496 ⟨a15495, a15492, trivial⟩

theorem a15497 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0387.g15497 ⟨trivial, trivial, a15496, trivial⟩

theorem a15498 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15498 ⟨trivial, trivial, trivial, trivial⟩

theorem a15499 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0387.g15499 ⟨trivial, trivial, a15498, trivial⟩

theorem a15500 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15500 ⟨trivial, trivial, trivial, trivial⟩

theorem a15501 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15501 ⟨trivial, a15500, trivial⟩

theorem a15502 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0387.g15502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15503 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0387.g15503 ⟨a15502, trivial, trivial, trivial⟩

theorem a15504 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0387.g15504 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15505 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15505 ⟨a15504, a15503, trivial⟩

theorem a15506 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15506 ⟨trivial, a15505, trivial⟩

theorem a15507 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0387.g15507 ⟨trivial, a15506, a15501, trivial⟩

theorem a15508 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15508 ⟨trivial, trivial, trivial, trivial⟩

theorem a15509 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15509 ⟨trivial, a15508, trivial⟩

theorem a15510 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15510 ⟨trivial, trivial, trivial⟩

theorem a15511 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0387.g15511 ⟨trivial, trivial, trivial, trivial, trivial, a15510, trivial⟩

theorem a15512 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15512 ⟨a15511, a15509, trivial⟩

theorem a15513 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15513 ⟨trivial, trivial, trivial, trivial⟩

theorem a15514 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0387.g15514 ⟨trivial, trivial, trivial, trivial, trivial, a15513, trivial⟩

theorem a15515 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0387.g15515 ⟨a15514, trivial, a15512, trivial⟩

theorem a15516 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15516 ⟨trivial, a15515, trivial⟩

theorem a15517 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15517 ⟨trivial, trivial, trivial, trivial⟩

theorem a15518 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0387.g15518 ⟨trivial, trivial, trivial, a15517, trivial⟩

theorem a15519 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 6, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0387.g15519 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
