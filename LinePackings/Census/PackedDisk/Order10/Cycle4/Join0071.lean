module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0284
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0285
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0286
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0287
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0070

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a11360 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0284.g11360 ⟨trivial, a11359, trivial, trivial, trivial, trivial, a11357, trivial⟩

theorem a11361 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0284.g11361 ⟨a11360, a11356, trivial, trivial, trivial, a11351, trivial⟩

theorem a11362 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11362 ⟨a11361, a11346, trivial⟩

theorem a11363 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0284.g11363 ⟨trivial, trivial, trivial⟩

theorem a11364 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11364 ⟨trivial, a11363, trivial⟩

theorem a11365 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11365 ⟨a11364, a11362, trivial⟩

theorem a11366 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0284.g11366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11367 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0284.g11367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11368 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0284.g11368 ⟨a11367, trivial, trivial, a11366, trivial⟩

theorem a11369 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11369 ⟨trivial, a11368, trivial⟩

theorem a11370 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11371 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11371 ⟨trivial, a11370, trivial⟩

theorem a11372 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0284.g11372 ⟨trivial, a11371, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11373 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0284.g11373 ⟨a11372, a11369, trivial, trivial, trivial⟩

theorem a11374 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11375 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0284.g11375 ⟨trivial, trivial, trivial, trivial, trivial, a11374, trivial⟩

theorem a11376 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11376 ⟨a11375, a11373, trivial⟩

theorem a11377 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0284.g11377 ⟨trivial, trivial, trivial, trivial⟩

theorem a11378 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0284.g11378 ⟨trivial, trivial, a11377, trivial⟩

theorem a11379 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0284.g11379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11380 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0284.g11380 ⟨a11379, trivial, trivial, trivial, trivial⟩

theorem a11381 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11381 ⟨trivial, a11380, trivial⟩

theorem a11382 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0284.g11382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11383 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0284.g11383 ⟨a11382, a11381, trivial, trivial, trivial, trivial⟩

theorem a11384 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0284.g11384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11385 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11385 ⟨trivial, a11384, trivial⟩

theorem a11386 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0284.g11386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11387 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0284.g11387 ⟨a11386, a11385, trivial, trivial, trivial, trivial⟩

theorem a11388 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11388 ⟨trivial, a11387, trivial⟩

theorem a11389 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0284.g11389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11390 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0284.g11390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11391 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11391 ⟨trivial, a11390, trivial⟩

theorem a11392 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0284.g11392 ⟨trivial, a11391, trivial, trivial, trivial, trivial, a11389, trivial⟩

theorem a11393 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0284.g11393 ⟨a11392, a11388, a11383, trivial⟩

theorem a11394 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11394 ⟨trivial, a11393, trivial⟩

theorem a11395 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11396 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11396 ⟨trivial, a11395, trivial⟩

theorem a11397 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0284.g11397 ⟨trivial, a11396, trivial, trivial, trivial, trivial⟩

theorem a11398 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11398 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11399 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11399 ⟨trivial, a11398, trivial⟩

theorem a11400 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0285.g11400 ⟨trivial, a11399, a11397, trivial⟩

theorem a11401 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0285.g11401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11402 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0285.g11402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11403 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11403 ⟨trivial, a11402, trivial⟩

theorem a11404 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0285.g11404 ⟨trivial, a11403, trivial, a11401, trivial⟩

theorem a11405 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11405 ⟨a11404, trivial⟩

theorem a11406 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0285.g11406 ⟨trivial, a11405, trivial, a11400, trivial⟩

theorem a11407 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0285.g11407 ⟨a11406, a11394, a11378, a11376, trivial⟩

theorem a11408 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11408 ⟨a11407, a11365, trivial⟩

theorem a11409 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11409 ⟨a11408, trivial⟩

theorem a11410 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0285.g11410 ⟨trivial, trivial, trivial⟩

theorem a11411 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11412 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0285.g11412 ⟨trivial, trivial, trivial, trivial, a11411, trivial⟩

theorem a11413 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0285.g11413 ⟨trivial, trivial, a11412, trivial⟩

theorem a11414 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11414 ⟨trivial, a11413, trivial⟩

theorem a11415 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0285.g11415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11416 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11416 ⟨a11415, trivial⟩

theorem a11417 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0285.g11417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11418 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0285.g11418 ⟨trivial, trivial, trivial, a11417, trivial⟩

theorem a11419 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11419 ⟨trivial, a11418, trivial⟩

theorem a11420 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0285.g11420 ⟨trivial, a11419, trivial, trivial, a11416, trivial⟩

theorem a11421 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0285.g11421 ⟨a11420, a11414, trivial, trivial, trivial⟩

theorem a11422 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11422 ⟨a11421, a11410, trivial⟩

theorem a11423 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0285.g11423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11424 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0285.g11424 ⟨a11423, trivial, trivial, trivial⟩

theorem a11425 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11425 ⟨a11424, a11422, trivial⟩

theorem a11426 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0285.g11426 ⟨trivial, trivial, trivial⟩

theorem a11427 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11428 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11428 ⟨a11427, trivial⟩

theorem a11429 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0285.g11429 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11430 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11430 ⟨a11429, trivial⟩

theorem a11431 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11431 ⟨trivial, a11430, trivial⟩

theorem a11432 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0285.g11432 ⟨trivial, a11431, trivial, trivial, trivial, a11428, trivial⟩

theorem a11433 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0285.g11433 ⟨a11432, a11426, trivial, trivial⟩

theorem a11434 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11435 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0285.g11435 ⟨trivial, trivial, trivial, trivial, a11434, trivial⟩

theorem a11436 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0285.g11436 ⟨a11435, trivial, a11433, trivial⟩

theorem a11437 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11438 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11438 ⟨trivial, a11437, trivial⟩

theorem a11439 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11439 ⟨trivial, a11438, trivial⟩

theorem a11440 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0286.g11440 ⟨trivial, a11439, trivial, trivial⟩

theorem a11441 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11442 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0286.g11442 ⟨trivial, trivial, a11441, trivial⟩

theorem a11443 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11443 ⟨trivial, a11442, trivial⟩

theorem a11444 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11445 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0286.g11445 ⟨trivial, trivial, a11444, trivial⟩

theorem a11446 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11447 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0286.g11447 ⟨trivial, trivial, trivial, a11446, trivial⟩

theorem a11448 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11448 ⟨trivial, a11447, trivial⟩

theorem a11449 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0286.g11449 ⟨trivial, a11448, trivial, trivial, trivial, trivial, a11445, trivial⟩

theorem a11450 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0286.g11450 ⟨a11449, a11443, trivial, trivial, trivial⟩

theorem a11451 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11452 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0286.g11452 ⟨trivial, trivial, trivial, trivial, trivial, a11451, trivial⟩

theorem a11453 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0286.g11453 ⟨a11452, a11450, trivial⟩

theorem a11454 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11454 ⟨trivial, a11453, trivial⟩

theorem a11455 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0286.g11455 ⟨trivial, trivial, trivial⟩

theorem a11456 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0286.g11456 ⟨trivial, a11455, trivial, trivial, trivial⟩

theorem a11457 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0286.g11457 ⟨trivial, trivial, trivial, a11456, trivial⟩

theorem a11458 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0286.g11458 ⟨trivial, trivial, trivial, trivial⟩

theorem a11459 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11459 ⟨trivial, a11458, trivial⟩

theorem a11460 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0286.g11460 ⟨trivial, a11459, trivial, trivial⟩

theorem a11461 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11461 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11462 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0286.g11462 ⟨trivial, trivial, a11461, trivial⟩

theorem a11463 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11463 ⟨trivial, a11462, trivial⟩

theorem a11464 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0286.g11464 ⟨trivial, a11463, trivial, trivial, trivial, trivial⟩

theorem a11465 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11466 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11466 ⟨trivial, a11465, trivial⟩

theorem a11467 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0286.g11467 ⟨trivial, a11466, a11464, trivial⟩

theorem a11468 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11468 ⟨trivial, a11467, trivial⟩

theorem a11469 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0286.g11469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11470 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0286.g11470 ⟨a11469, a11468, trivial, a11460, trivial, trivial, trivial, a11457, trivial⟩

theorem a11471 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0286.g11471 ⟨a11470, a11454, a11440, trivial, trivial, a11436, trivial⟩

theorem a11472 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0286.g11472 ⟨a11471, a11425, trivial⟩

theorem a11473 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11474 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11474 ⟨trivial, a11473, trivial⟩

theorem a11475 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11475 ⟨trivial, a11474, trivial⟩

theorem a11476 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11477 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0286.g11477 ⟨a11476, a11475, trivial, trivial, trivial⟩

theorem a11478 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0286.g11478 ⟨a11477, trivial, trivial⟩

theorem a11479 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0286.g11479 ⟨trivial, trivial, trivial⟩

theorem a11480 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11480 ⟨trivial, a11479, trivial⟩

theorem a11481 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11482 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0287.g11482 ⟨a11481, a11480, trivial, trivial, trivial⟩

theorem a11483 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11483 ⟨trivial, a11482, trivial⟩

theorem a11484 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0287.g11484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11485 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0287.g11485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11486 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11486 ⟨trivial, a11485, trivial⟩

theorem a11487 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0287.g11487 ⟨trivial, a11486, trivial, trivial, trivial, a11484, trivial⟩

theorem a11488 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0287.g11488 ⟨a11487, a11483, trivial, trivial, trivial⟩

theorem a11489 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11489 ⟨a11488, a11478, trivial⟩

theorem a11490 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11490 ⟨trivial, trivial, trivial, trivial⟩

theorem a11491 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11491 ⟨trivial, a11490, trivial⟩

theorem a11492 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0287.g11492 ⟨trivial, trivial, trivial⟩

theorem a11493 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11493 ⟨trivial, a11492, trivial⟩

theorem a11494 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11494 ⟨trivial, trivial, trivial, trivial⟩

theorem a11495 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0287.g11495 ⟨trivial, trivial, trivial, trivial, trivial, a11494, trivial⟩

theorem a11496 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0287.g11496 ⟨a11495, a11493, trivial, trivial, trivial, a11491, trivial⟩

theorem a11497 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0287.g11497 ⟨a11496, trivial, trivial, trivial⟩

theorem a11498 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11498 ⟨trivial, trivial, trivial, trivial⟩

theorem a11499 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11499 ⟨trivial, a11498, trivial⟩

theorem a11500 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11500 ⟨trivial, a11499, trivial⟩

theorem a11501 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11502 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0287.g11502 ⟨a11501, a11500, trivial, trivial, trivial⟩

theorem a11503 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0287.g11503 ⟨trivial, trivial, trivial⟩

theorem a11504 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11504 ⟨trivial, a11503, trivial⟩

theorem a11505 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11506 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0287.g11506 ⟨a11505, a11504, trivial, trivial, trivial⟩

theorem a11507 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11507 ⟨trivial, a11506, trivial⟩

theorem a11508 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0287.g11508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11509 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0287.g11509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11510 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11510 ⟨trivial, a11509, trivial⟩

theorem a11511 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0287.g11511 ⟨trivial, a11510, trivial, trivial, trivial, trivial, a11508, trivial⟩

theorem a11512 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0287.g11512 ⟨a11511, a11507, trivial, trivial, trivial, a11502, trivial⟩

theorem a11513 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11513 ⟨a11512, a11497, trivial⟩

theorem a11514 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0287.g11514 ⟨trivial, trivial, trivial⟩

theorem a11515 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11515 ⟨a11514, a11513, trivial⟩

theorem a11516 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0287.g11516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11517 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0287.g11517 ⟨a11516, trivial, trivial, trivial⟩

theorem a11518 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0287.g11518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11519 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 2, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0287.g11519 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
