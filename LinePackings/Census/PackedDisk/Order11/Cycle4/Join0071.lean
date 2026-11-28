module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0284
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0285
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0286
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0287
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0069
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0070

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a11360 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11360 ⟨trivial, a11359, trivial⟩

theorem a11361 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0284.g11361 ⟨trivial, a11360, a11358, trivial, trivial, trivial, trivial, a11357, trivial⟩

theorem a11362 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0284.g11362 ⟨a11361, a11356, trivial, trivial, trivial⟩

theorem a11363 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11363 ⟨trivial, a11362, trivial⟩

theorem a11364 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0284.g11364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11365 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11365 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11366 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11366 ⟨trivial, a11365, trivial⟩

theorem a11367 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0284.g11367 ⟨trivial, a11366, trivial, trivial, trivial, trivial, a11364, trivial⟩

theorem a11368 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0284.g11368 ⟨a11367, a11363, a11351, trivial, a11350, trivial⟩

theorem a11369 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11370 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11370 ⟨trivial, a11369, trivial⟩

theorem a11371 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11371 ⟨a11370, a11368, trivial⟩

theorem a11372 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0284.g11372 ⟨trivial, trivial, trivial, trivial⟩

theorem a11373 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0284.g11373 ⟨trivial, a11372, trivial, trivial, trivial⟩

theorem a11374 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11374 ⟨trivial, a11373, trivial⟩

theorem a11375 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0284.g11375 ⟨trivial, a11374, trivial, trivial, trivial, trivial⟩

theorem a11376 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0284.g11376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11377 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0284.g11377 ⟨trivial, trivial, trivial, trivial⟩

theorem a11378 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0284.g11378 ⟨trivial, a11377, trivial, trivial, trivial, trivial⟩

theorem a11379 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11379 ⟨trivial, a11378, trivial⟩

theorem a11380 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0284.g11380 ⟨trivial, a11379, trivial, trivial, trivial, a11376, trivial⟩

theorem a11381 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11381 ⟨trivial, a11380, trivial⟩

theorem a11382 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0284.g11382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11383 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0284.g11383 ⟨a11382, trivial⟩

theorem a11384 : GoodAt (mkPar 11 4) tab11 [5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0284.g11384 ⟨a11383, trivial, trivial, trivial, trivial, trivial⟩

theorem a11385 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0284.g11385 ⟨a11384, a11381, trivial, trivial, trivial, a11375, trivial⟩

theorem a11386 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0284.g11386 ⟨a11385, a11371, trivial, trivial, trivial, a11346, trivial⟩

theorem a11387 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0284.g11387 ⟨a11386, a11329, a11254, trivial, trivial, a11253, trivial⟩

theorem a11388 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0284.g11388 ⟨a11387, trivial, a11195, trivial⟩

theorem a11389 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11389 ⟨a11388, a11087, trivial⟩

theorem a11390 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0284.g11390 ⟨trivial, trivial, trivial⟩

theorem a11391 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0284.g11391 ⟨trivial, trivial, trivial, trivial⟩

theorem a11392 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0284.g11392 ⟨a11391, a11390, trivial⟩

theorem a11393 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11393 ⟨trivial, a11392, trivial⟩

theorem a11394 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0284.g11394 ⟨trivial, trivial, trivial, trivial⟩

theorem a11395 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0284.g11395 ⟨trivial, a11394, trivial⟩

theorem a11396 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0284.g11396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11397 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0284.g11397 ⟨a11396, a11395, trivial, trivial, trivial⟩

theorem a11398 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0284.g11398 ⟨a11397, a11393, trivial, trivial⟩

theorem a11399 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0284.g11399 ⟨a11398, trivial⟩

theorem a11400 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0285.g11400 ⟨trivial, trivial, trivial⟩

theorem a11401 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11401 ⟨trivial, a11400, trivial⟩

theorem a11402 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0285.g11402 ⟨trivial, trivial, trivial, trivial⟩

theorem a11403 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11403 ⟨trivial, a11402, trivial⟩

theorem a11404 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0285.g11404 ⟨trivial, a11403, trivial, trivial, trivial, trivial⟩

theorem a11405 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0285.g11405 ⟨a11404, a11401, trivial, trivial⟩

theorem a11406 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11406 ⟨trivial, a11405, trivial⟩

theorem a11407 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0285.g11407 ⟨trivial, trivial, trivial, trivial⟩

theorem a11408 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0285.g11408 ⟨trivial, trivial, trivial⟩

theorem a11409 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11409 ⟨trivial, a11408, trivial⟩

theorem a11410 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0285.g11410 ⟨trivial, a11409, trivial, trivial, trivial⟩

theorem a11411 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11411 ⟨trivial, a11410, trivial⟩

theorem a11412 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0285.g11412 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11413 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0285.g11413 ⟨a11412, a11411, trivial, trivial, a11407, trivial⟩

theorem a11414 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0285.g11414 ⟨a11413, a11406, trivial, trivial⟩

theorem a11415 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11415 ⟨a11414, a11399, trivial⟩

theorem a11416 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0285.g11416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11417 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0285.g11417 ⟨a11416, trivial, trivial⟩

theorem a11418 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0285.g11418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11419 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11419 ⟨a11418, a11417, trivial⟩

theorem a11420 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0285.g11420 ⟨trivial, trivial, trivial, trivial⟩

theorem a11421 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11422 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11422 ⟨trivial, a11421, trivial⟩

theorem a11423 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0285.g11423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11424 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0285.g11424 ⟨a11423, a11422, trivial, trivial, trivial, a11420, trivial⟩

theorem a11425 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0285.g11425 ⟨a11424, trivial, a11419, trivial⟩

theorem a11426 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11426 ⟨a11425, a11415, trivial⟩

theorem a11427 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0285.g11427 ⟨trivial, trivial, trivial⟩

theorem a11428 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11428 ⟨trivial, a11427, trivial⟩

theorem a11429 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11429 ⟨trivial, a11428, trivial⟩

theorem a11430 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11430 ⟨a11429, a11426, trivial⟩

theorem a11431 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0285.g11431 ⟨a11430, a11389, trivial⟩

theorem a11432 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11433 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0285.g11433 ⟨a11432, trivial, trivial⟩

theorem a11434 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0285.g11434 ⟨trivial, a11433, trivial⟩

theorem a11435 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0285.g11435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11436 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0285.g11436 ⟨a11435, a11434, trivial, trivial⟩

theorem a11437 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0285.g11437 ⟨trivial, trivial, trivial, trivial⟩

theorem a11438 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11438 ⟨a11437, trivial⟩

theorem a11439 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0285.g11439 ⟨a11438, trivial⟩

theorem a11440 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0286.g11440 ⟨trivial, trivial, trivial, trivial⟩

theorem a11441 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0286.g11441 ⟨a11440, trivial⟩

theorem a11442 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0286.g11442 ⟨trivial, a11441, trivial, trivial⟩

theorem a11443 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0286.g11443 ⟨a11442, a11439, trivial⟩

theorem a11444 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11445 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0286.g11445 ⟨a11444, trivial, trivial, trivial⟩

theorem a11446 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11447 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0286.g11447 ⟨a11446, a11445, trivial⟩

theorem a11448 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11448 ⟨trivial, a11447, trivial⟩

theorem a11449 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0286.g11449 ⟨trivial, trivial, trivial, trivial⟩

theorem a11450 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0286.g11450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11451 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0286.g11451 ⟨a11450, trivial, trivial, a11449, trivial⟩

theorem a11452 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11452 ⟨trivial, a11451, trivial⟩

theorem a11453 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11454 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0286.g11454 ⟨trivial, trivial, a11453, trivial⟩

theorem a11455 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11455 ⟨trivial, a11454, trivial⟩

theorem a11456 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0286.g11456 ⟨trivial, trivial, trivial, trivial⟩

theorem a11457 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0286.g11457 ⟨trivial, trivial, trivial, trivial, trivial, a11456, trivial⟩

theorem a11458 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0286.g11458 ⟨a11457, a11455, trivial, trivial, trivial, a11452, trivial⟩

theorem a11459 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0286.g11459 ⟨a11458, a11448, trivial, trivial, trivial, trivial⟩

theorem a11460 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0286.g11460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11461 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0286.g11461 ⟨trivial, trivial, a11460, trivial⟩

theorem a11462 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11462 ⟨trivial, a11461, trivial⟩

theorem a11463 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0286.g11463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11464 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0286.g11464 ⟨a11463, a11462, trivial, trivial, trivial, trivial, trivial⟩

theorem a11465 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11465 ⟨trivial, a11464, trivial⟩

theorem a11466 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0286.g11466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11467 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0286.g11467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11468 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11468 ⟨trivial, a11467, trivial⟩

theorem a11469 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0286.g11469 ⟨trivial, a11468, trivial, trivial, trivial, trivial, a11466, trivial⟩

theorem a11470 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0286.g11470 ⟨a11469, a11465, trivial, trivial, trivial, trivial, trivial⟩

theorem a11471 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0286.g11471 ⟨a11470, trivial, a11459, trivial⟩

theorem a11472 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0286.g11472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11473 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11473 ⟨trivial, a11472, trivial⟩

theorem a11474 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0286.g11474 ⟨trivial, a11473, trivial⟩

theorem a11475 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0286.g11475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11476 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0286.g11476 ⟨a11475, a11474, trivial, trivial, trivial, trivial, trivial⟩

theorem a11477 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0286.g11477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11478 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0286.g11478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a11477, trivial⟩

theorem a11479 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0286.g11479 ⟨a11478, trivial, a11476, trivial⟩

theorem a11480 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0287.g11480 ⟨trivial, trivial, trivial⟩

theorem a11481 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0287.g11481 ⟨trivial, a11480, trivial, trivial⟩

theorem a11482 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11483 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11484 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11484 ⟨trivial, a11483, trivial⟩

theorem a11485 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0287.g11485 ⟨trivial, a11484, trivial, a11482, trivial⟩

theorem a11486 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11487 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11488 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11488 ⟨trivial, a11487, trivial⟩

theorem a11489 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0287.g11489 ⟨trivial, a11488, trivial, trivial, a11486, trivial⟩

theorem a11490 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11490 ⟨trivial, a11489, trivial⟩

theorem a11491 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11492 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0287.g11492 ⟨a11491, a11490, trivial, trivial, trivial, trivial, trivial, a11485, trivial⟩

theorem a11493 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0287.g11493 ⟨a11492, a11481, trivial, trivial, a11479, trivial⟩

theorem a11494 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11494 ⟨a11493, a11471, trivial⟩

theorem a11495 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11495 ⟨trivial, trivial, trivial, trivial⟩

theorem a11496 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11496 ⟨trivial, a11495, trivial⟩

theorem a11497 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11497 ⟨trivial, a11496, trivial⟩

theorem a11498 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11498 ⟨a11497, a11494, trivial⟩

theorem a11499 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0287.g11499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11500 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0287.g11500 ⟨trivial, trivial, trivial, a11499, trivial⟩

theorem a11501 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11501 ⟨trivial, a11500, trivial⟩

theorem a11502 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11502 ⟨trivial, a11501, trivial⟩

theorem a11503 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11503 ⟨trivial, trivial, trivial, trivial⟩

theorem a11504 : GoodAt (mkPar 11 4) tab11 [5, 5, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11504 ⟨trivial, a11503, trivial⟩

theorem a11505 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0287.g11505 ⟨trivial, a11504, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11506 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0287.g11506 ⟨a11505, a11502, trivial, trivial, trivial, trivial, trivial⟩

theorem a11507 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11508 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11508 ⟨trivial, a11507, trivial⟩

theorem a11509 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0287.g11509 ⟨trivial, a11508, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11510 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0287.g11510 ⟨a11509, trivial, a11506, trivial⟩

theorem a11511 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0287.g11511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11512 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0287.g11512 ⟨a11511, a11510, trivial⟩

theorem a11513 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0287.g11513 ⟨trivial, trivial, trivial, trivial⟩

theorem a11514 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0287.g11514 ⟨a11513, trivial⟩

theorem a11515 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0287.g11515 ⟨trivial, a11514, trivial, trivial⟩

theorem a11516 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0287.g11516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11517 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11517 ⟨trivial, a11516, trivial⟩

theorem a11518 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0287.g11518 ⟨trivial, a11517, trivial⟩

theorem a11519 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 0, 3, 3, 0, 0, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0287.g11519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
