module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0384
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0385
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0386
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0387
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0095

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a15360 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0384.g15360 ⟨trivial, a15359, trivial, trivial, trivial⟩

theorem a15361 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15361 ⟨a15360, a15358, trivial⟩

theorem a15362 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15362 ⟨trivial, trivial, trivial⟩

theorem a15363 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15364 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0384.g15364 ⟨a15363, a15362, trivial, trivial⟩

theorem a15365 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15365 ⟨trivial, a15364, trivial⟩

theorem a15366 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0384.g15366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15367 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15367 ⟨trivial, a15366, trivial⟩

theorem a15368 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0384.g15368 ⟨trivial, a15367, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15369 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0384.g15369 ⟨a15368, a15365, trivial, trivial, trivial⟩

theorem a15370 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15370 ⟨a15369, a15361, trivial⟩

theorem a15371 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0384.g15371 ⟨trivial, trivial, trivial, trivial⟩

theorem a15372 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15373 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0384.g15373 ⟨a15372, trivial, trivial, trivial, trivial⟩

theorem a15374 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15374 ⟨a15373, a15371, trivial⟩

theorem a15375 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15376 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0384.g15376 ⟨a15375, trivial, trivial⟩

theorem a15377 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15378 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0384.g15378 ⟨a15377, trivial, trivial, trivial⟩

theorem a15379 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15379 ⟨trivial, a15378, trivial⟩

theorem a15380 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0384.g15380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15381 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0384.g15381 ⟨a15380, a15379, trivial, trivial, a15376, trivial⟩

theorem a15382 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15382 ⟨a15381, a15374, trivial⟩

theorem a15383 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15383 ⟨trivial, a15382, trivial⟩

theorem a15384 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0384.g15384 ⟨trivial, trivial, trivial, trivial⟩

theorem a15385 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15385 ⟨trivial, a15384, trivial⟩

theorem a15386 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15387 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0384.g15387 ⟨a15386, a15385, trivial⟩

theorem a15388 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0384.g15388 ⟨trivial, trivial, trivial⟩

theorem a15389 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15390 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0384.g15390 ⟨a15389, trivial, trivial⟩

theorem a15391 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15391 ⟨trivial, a15390, trivial⟩

theorem a15392 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0384.g15392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15393 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0384.g15393 ⟨a15392, a15391, a15388, trivial⟩

theorem a15394 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15394 ⟨trivial, a15393, trivial⟩

theorem a15395 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0384.g15395 ⟨trivial, trivial, trivial, trivial⟩

theorem a15396 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0384.g15396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15397 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0384.g15397 ⟨trivial, a15396, trivial⟩

theorem a15398 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0384.g15398 ⟨trivial, a15397, trivial, trivial, trivial, trivial, trivial, a15395, trivial⟩

theorem a15399 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0384.g15399 ⟨a15398, a15394, trivial, trivial, a15387, trivial⟩

theorem a15400 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0385.g15400 ⟨a15399, a15383, a15370, trivial⟩

theorem a15401 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15401 ⟨trivial, trivial, trivial, trivial⟩

theorem a15402 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15402 ⟨trivial, a15401, trivial⟩

theorem a15403 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15403 ⟨a15402, a15400, trivial⟩

theorem a15404 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15404 ⟨trivial, trivial, trivial, trivial⟩

theorem a15405 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15406 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0385.g15406 ⟨a15405, trivial, a15404, trivial⟩

theorem a15407 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0385.g15407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15408 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15408 ⟨a15407, a15406, trivial⟩

theorem a15409 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15410 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0385.g15410 ⟨a15409, trivial, trivial, trivial⟩

theorem a15411 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15411 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15412 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0385.g15412 ⟨a15411, trivial, a15410, trivial⟩

theorem a15413 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15414 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0385.g15414 ⟨a15413, a15412, trivial⟩

theorem a15415 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15415 ⟨trivial, a15414, trivial⟩

theorem a15416 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15416 ⟨trivial, trivial, trivial⟩

theorem a15417 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15417 ⟨trivial, trivial, trivial, trivial⟩

theorem a15418 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15418 ⟨trivial, a15417, trivial⟩

theorem a15419 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0385.g15419 ⟨trivial, a15418, trivial, trivial, trivial, a15416, trivial⟩

theorem a15420 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0385.g15420 ⟨a15419, a15415, trivial, a15408, trivial⟩

theorem a15421 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15421 ⟨trivial, trivial, trivial, trivial⟩

theorem a15422 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0385.g15422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15423 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0385.g15423 ⟨a15422, trivial, trivial, trivial⟩

theorem a15424 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15424 ⟨trivial, a15423, trivial⟩

theorem a15425 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0385.g15425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15426 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15426 ⟨trivial, a15425, trivial⟩

theorem a15427 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0385.g15427 ⟨trivial, a15426, trivial, trivial, trivial, trivial, trivial⟩

theorem a15428 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0385.g15428 ⟨a15427, a15424, trivial, a15421, trivial⟩

theorem a15429 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0385.g15429 ⟨a15428, trivial⟩

theorem a15430 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0385.g15430 ⟨trivial, a15429, trivial⟩

theorem a15431 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15431 ⟨trivial, trivial, trivial, trivial⟩

theorem a15432 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15432 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15433 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0385.g15433 ⟨a15432, trivial, a15431, trivial⟩

theorem a15434 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0385.g15434 ⟨trivial, trivial, trivial, trivial⟩

theorem a15435 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0385.g15435 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15436 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0385.g15436 ⟨a15435, trivial, trivial, trivial⟩

theorem a15437 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0385.g15437 ⟨trivial, trivial, trivial⟩

theorem a15438 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0385.g15438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15439 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0385.g15439 ⟨a15438, a15437, a15436, trivial⟩

theorem a15440 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15440 ⟨trivial, a15439, trivial⟩

theorem a15441 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15441 ⟨trivial, trivial, trivial, trivial⟩

theorem a15442 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0386.g15442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15443 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15443 ⟨trivial, a15442, trivial⟩

theorem a15444 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0386.g15444 ⟨trivial, a15443, trivial, trivial, trivial, a15441, trivial⟩

theorem a15445 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0386.g15445 ⟨a15444, a15440, a15434, a15433, trivial⟩

theorem a15446 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15446 ⟨trivial, a15445, trivial⟩

theorem a15447 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0386.g15447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15448 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15448 ⟨trivial, trivial, a15447, trivial⟩

theorem a15449 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15449 ⟨trivial, a15448, trivial⟩

theorem a15450 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0386.g15450 ⟨trivial, a15449, trivial, trivial, trivial, trivial⟩

theorem a15451 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0386.g15451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15452 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15452 ⟨trivial, a15451, trivial⟩

theorem a15453 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0386.g15453 ⟨trivial, a15452, trivial, trivial, trivial, trivial⟩

theorem a15454 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0386.g15454 ⟨a15453, trivial⟩

theorem a15455 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0386.g15455 ⟨trivial, a15454, trivial, trivial, a15450, trivial⟩

theorem a15456 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0386.g15456 ⟨a15455, a15446, a15430, trivial, a15420, trivial⟩

theorem a15457 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0386.g15457 ⟨a15456, a15403, a15357, trivial, a15338, trivial⟩

theorem a15458 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0386.g15458 ⟨a15457, trivial, trivial⟩

theorem a15459 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0386.g15459 ⟨a15458, a15292, trivial⟩

theorem a15460 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0386.g15460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15461 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0386.g15461 ⟨a15460, trivial⟩

theorem a15462 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0386.g15462 ⟨a15461, trivial⟩

theorem a15463 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15463 ⟨trivial, trivial, trivial, trivial⟩

theorem a15464 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15464 ⟨trivial, a15463, trivial⟩

theorem a15465 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0386.g15465 ⟨trivial, a15464, trivial, trivial, trivial⟩

theorem a15466 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0386.g15466 ⟨a15465, trivial, trivial⟩

theorem a15467 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15467 ⟨trivial, trivial, trivial, trivial⟩

theorem a15468 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0386.g15468 ⟨a15467, a15466, trivial⟩

theorem a15469 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15469 ⟨trivial, a15468, trivial⟩

theorem a15470 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15470 ⟨trivial, a15469, trivial⟩

theorem a15471 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15471 ⟨trivial, trivial, trivial, trivial⟩

theorem a15472 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0386.g15472 ⟨trivial, trivial, trivial, trivial⟩

theorem a15473 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15473 ⟨trivial, a15472, trivial⟩

theorem a15474 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0386.g15474 ⟨trivial, trivial, a15473, trivial⟩

theorem a15475 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15475 ⟨trivial, a15474, trivial⟩

theorem a15476 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0386.g15476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15477 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0386.g15477 ⟨trivial, a15476, trivial⟩

theorem a15478 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0386.g15478 ⟨trivial, a15477, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15479 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0386.g15479 ⟨a15478, a15475, trivial, trivial, trivial, trivial, a15471, trivial⟩

theorem a15480 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0387.g15480 ⟨a15479, a15470, trivial, trivial⟩

theorem a15481 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15481 ⟨a15480, a15462, trivial⟩

theorem a15482 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0387.g15482 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15483 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0387.g15483 ⟨a15482, trivial, trivial, trivial⟩

theorem a15484 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0387.g15484 ⟨a15483, trivial, trivial⟩

theorem a15485 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0387.g15485 ⟨a15484, trivial⟩

theorem a15486 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15486 ⟨trivial, a15485, trivial⟩

theorem a15487 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15487 ⟨trivial, trivial, trivial⟩

theorem a15488 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0387.g15488 ⟨a15487, trivial⟩

theorem a15489 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15489 ⟨trivial, a15488, trivial⟩

theorem a15490 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15490 ⟨trivial, trivial, trivial, trivial⟩

theorem a15491 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15491 ⟨trivial, a15490, trivial⟩

theorem a15492 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0387.g15492 ⟨trivial, a15491, trivial, trivial, a15489, trivial⟩

theorem a15493 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0387.g15493 ⟨a15492, a15486, trivial⟩

theorem a15494 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0387.g15494 ⟨trivial, trivial, trivial, trivial⟩

theorem a15495 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15495 ⟨trivial, a15494, trivial⟩

theorem a15496 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0387.g15496 ⟨trivial, a15495, trivial, trivial, trivial⟩

theorem a15497 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0387.g15497 ⟨a15496, trivial, trivial⟩

theorem a15498 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15498 ⟨trivial, a15497, trivial⟩

theorem a15499 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15499 ⟨trivial, a15498, trivial⟩

theorem a15500 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0387.g15500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15501 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0387.g15501 ⟨a15500, trivial, trivial⟩

theorem a15502 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15502 ⟨trivial, a15501, trivial⟩

theorem a15503 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15503 ⟨trivial, a15502, trivial⟩

theorem a15504 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15504 ⟨trivial, a15503, trivial⟩

theorem a15505 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15505 ⟨trivial, trivial, trivial⟩

theorem a15506 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15506 ⟨trivial, a15505, trivial⟩

theorem a15507 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15507 ⟨trivial, a15506, trivial⟩

theorem a15508 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15508 ⟨trivial, trivial, trivial⟩

theorem a15509 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0387.g15509 ⟨trivial, trivial, a15508, trivial⟩

theorem a15510 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15510 ⟨trivial, a15509, trivial⟩

theorem a15511 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0387.g15511 ⟨trivial, a15510, trivial, trivial, a15507, trivial⟩

theorem a15512 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0387.g15512 ⟨a15511, a15504, a15499, trivial⟩

theorem a15513 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15513 ⟨trivial, a15512, trivial⟩

theorem a15514 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15514 ⟨trivial, trivial, trivial⟩

theorem a15515 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0387.g15515 ⟨trivial, trivial, trivial⟩

theorem a15516 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0387.g15516 ⟨a15515, trivial⟩

theorem a15517 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15517 ⟨trivial, a15516, trivial⟩

theorem a15518 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0387.g15518 ⟨trivial, a15517, trivial⟩

theorem a15519 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0387.g15519 ⟨trivial, a15518, a15514, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
