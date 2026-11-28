module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0284
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0285
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0286
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0287
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0070

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a11360 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11360 ⟨trivial, a11359, trivial⟩

theorem a11361 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0284.g11361 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0284.g11362 ⟨a11361, trivial, trivial, trivial⟩

theorem a11363 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0284.g11363 ⟨trivial, trivial, trivial⟩

theorem a11364 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11364 ⟨trivial, a11363, trivial⟩

theorem a11365 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0284.g11365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11366 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0284.g11366 ⟨a11365, a11364, trivial, trivial, trivial, a11362, trivial⟩

theorem a11367 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0284.g11367 ⟨a11366, a11360, trivial, trivial⟩

theorem a11368 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11368 ⟨trivial, a11367, trivial⟩

theorem a11369 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0284.g11369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11370 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0284.g11370 ⟨a11369, trivial, trivial, trivial⟩

theorem a11371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0284.g11371 ⟨trivial, trivial, trivial⟩

theorem a11372 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11372 ⟨trivial, a11371, trivial⟩

theorem a11373 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0284.g11373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11374 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0284.g11374 ⟨a11373, a11372, trivial, trivial, trivial⟩

theorem a11375 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11375 ⟨trivial, a11374, trivial⟩

theorem a11376 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0284.g11376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11377 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0284.g11377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11376, trivial⟩

theorem a11378 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0284.g11378 ⟨a11377, a11375, trivial, trivial, trivial, a11370, trivial⟩

theorem a11379 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0284.g11379 ⟨a11378, a11368, a11358, trivial⟩

theorem a11380 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0284.g11380 ⟨trivial, trivial, trivial, trivial⟩

theorem a11381 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0284.g11381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11382 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0284.g11382 ⟨a11381, trivial, trivial, trivial⟩

theorem a11383 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11383 ⟨trivial, a11382, trivial⟩

theorem a11384 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0284.g11384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0284.g11385 ⟨a11384, a11383, trivial, a11380, trivial⟩

theorem a11386 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0284.g11386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11387 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0284.g11387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0284.g11388 ⟨a11387, trivial, trivial, trivial, trivial⟩

theorem a11389 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11389 ⟨trivial, a11388, trivial⟩

theorem a11390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0284.g11390 ⟨trivial, a11389, trivial, a11386, trivial⟩

theorem a11391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11391 ⟨trivial, a11390, trivial⟩

theorem a11392 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0284.g11392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11393 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0284.g11393 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11394 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0284.g11394 ⟨trivial, a11393, trivial⟩

theorem a11395 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0284.g11395 ⟨trivial, a11394, trivial, trivial, trivial, trivial, a11392, trivial⟩

theorem a11396 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0284.g11396 ⟨a11395, a11391, trivial, trivial, a11385, trivial⟩

theorem a11397 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0284.g11397 ⟨a11396, a11379, trivial⟩

theorem a11398 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0284.g11398 ⟨a11397, trivial⟩

theorem a11399 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0284.g11399 ⟨trivial, trivial, trivial, trivial⟩

theorem a11400 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11400 ⟨trivial, a11399, trivial⟩

theorem a11401 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0285.g11401 ⟨a11400, trivial⟩

theorem a11402 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0285.g11402 ⟨a11401, a11398, trivial, trivial⟩

theorem a11403 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0285.g11403 ⟨trivial, trivial, trivial⟩

theorem a11404 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0285.g11404 ⟨trivial, trivial, trivial, trivial⟩

theorem a11405 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11405 ⟨trivial, a11404, trivial⟩

theorem a11406 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11406 ⟨trivial, a11405, trivial⟩

theorem a11407 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0285.g11407 ⟨trivial, trivial, trivial⟩

theorem a11408 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0285.g11408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11407, trivial⟩

theorem a11409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0285.g11409 ⟨a11408, a11406, trivial, trivial, trivial, trivial⟩

theorem a11410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0285.g11410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11411 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0285.g11411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11412 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11412 ⟨trivial, a11411, trivial⟩

theorem a11413 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0285.g11413 ⟨trivial, a11412, trivial, trivial, trivial, trivial, a11410, trivial⟩

theorem a11414 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0285.g11414 ⟨a11413, a11409, trivial⟩

theorem a11415 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11415 ⟨trivial, a11414, trivial⟩

theorem a11416 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0285.g11416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11417 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11417 ⟨trivial, a11416, trivial⟩

theorem a11418 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0285.g11418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0285.g11419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11420 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11420 ⟨trivial, a11419, trivial⟩

theorem a11421 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0285.g11421 ⟨trivial, a11420, a11418, trivial⟩

theorem a11422 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11422 ⟨trivial, a11421, trivial⟩

theorem a11423 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0285.g11423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11424 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0285.g11424 ⟨a11423, a11422, trivial, trivial, trivial, trivial, a11417, trivial⟩

theorem a11425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0285.g11425 ⟨a11424, a11415, a11403, trivial, trivial, trivial⟩

theorem a11426 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0285.g11426 ⟨a11425, trivial, trivial⟩

theorem a11427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0285.g11427 ⟨trivial, trivial, trivial, trivial⟩

theorem a11428 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0285.g11428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11429 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11429 ⟨trivial, a11428, trivial⟩

theorem a11430 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11430 ⟨trivial, a11429, trivial⟩

theorem a11431 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0285.g11431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11432 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0285.g11432 ⟨a11431, a11430, trivial, trivial, trivial, trivial, a11427, trivial⟩

theorem a11433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0285.g11433 ⟨a11432, trivial, trivial⟩

theorem a11434 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0285.g11434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11435 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0285.g11435 ⟨a11434, trivial, trivial, trivial, trivial⟩

theorem a11436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0285.g11436 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11437 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0285.g11437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11436, trivial⟩

theorem a11438 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0285.g11438 ⟨a11437, a11435, trivial⟩

theorem a11439 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0285.g11439 ⟨trivial, a11438, trivial⟩

theorem a11440 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0286.g11440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11441 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0286.g11441 ⟨trivial, trivial, a11440, trivial⟩

theorem a11442 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11442 ⟨trivial, a11441, trivial⟩

theorem a11443 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0286.g11443 ⟨trivial, a11442, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11444 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0286.g11444 ⟨a11443, a11439, trivial, trivial⟩

theorem a11445 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11445 ⟨trivial, a11444, trivial⟩

theorem a11446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0286.g11446 ⟨trivial, trivial, trivial⟩

theorem a11447 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11447 ⟨trivial, a11446, trivial⟩

theorem a11448 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0286.g11448 ⟨trivial, a11447, trivial, trivial⟩

theorem a11449 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0286.g11449 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0286.g11450 ⟨trivial, trivial, a11449, trivial⟩

theorem a11451 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11451 ⟨trivial, a11450, trivial⟩

theorem a11452 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0286.g11452 ⟨trivial, a11451, trivial, trivial, trivial⟩

theorem a11453 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11453 ⟨trivial, a11452, trivial⟩

theorem a11454 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0286.g11454 ⟨trivial, a11453, trivial, trivial, trivial, trivial, a11448, trivial⟩

theorem a11455 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0286.g11455 ⟨a11454, a11445, trivial, trivial, a11433, trivial⟩

theorem a11456 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0286.g11456 ⟨a11455, a11426, trivial⟩

theorem a11457 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0286.g11457 ⟨trivial, trivial, trivial⟩

theorem a11458 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11458 ⟨trivial, a11457, trivial⟩

theorem a11459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0286.g11459 ⟨trivial, a11458, trivial, trivial, trivial, trivial, trivial⟩

theorem a11460 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0286.g11460 ⟨a11459, trivial, trivial⟩

theorem a11461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0286.g11461 ⟨trivial, trivial, trivial, trivial⟩

theorem a11462 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0286.g11462 ⟨trivial, trivial, trivial⟩

theorem a11463 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11463 ⟨trivial, a11462, trivial⟩

theorem a11464 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0286.g11464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11465 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0286.g11465 ⟨a11464, a11463, trivial, trivial, trivial, trivial, a11461, trivial⟩

theorem a11466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0286.g11466 ⟨a11465, trivial, trivial⟩

theorem a11467 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11467 ⟨trivial, a11466, trivial⟩

theorem a11468 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0286.g11468 ⟨trivial, trivial, trivial, trivial⟩

theorem a11469 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11469 ⟨trivial, a11468, trivial⟩

theorem a11470 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0286.g11470 ⟨trivial, a11469, trivial, trivial, trivial, trivial, trivial⟩

theorem a11471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0286.g11471 ⟨a11470, a11467, a11460, trivial⟩

theorem a11472 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0286.g11472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11473 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0286.g11473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11474 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0286.g11474 ⟨a11473, a11472, trivial⟩

theorem a11475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11475 ⟨trivial, a11474, trivial⟩

theorem a11476 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0286.g11476 ⟨trivial, trivial, trivial, trivial⟩

theorem a11477 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0286.g11477 ⟨trivial, a11476, trivial⟩

theorem a11478 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0286.g11478 ⟨trivial, a11477, trivial, trivial, trivial, trivial, trivial⟩

theorem a11479 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0286.g11479 ⟨a11478, a11475, trivial, trivial⟩

theorem a11480 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0287.g11480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11481 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0287.g11481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0287.g11482 ⟨a11481, a11480, trivial⟩

theorem a11483 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11483 ⟨trivial, a11482, trivial⟩

theorem a11484 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0287.g11484 ⟨trivial, trivial, trivial, trivial⟩

theorem a11485 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11485 ⟨trivial, a11484, trivial⟩

theorem a11486 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0287.g11486 ⟨trivial, a11485, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0287.g11487 ⟨a11486, a11483, trivial, trivial⟩

theorem a11488 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11488 ⟨trivial, a11487, trivial⟩

theorem a11489 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0287.g11489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11490 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11490 ⟨trivial, a11489, trivial⟩

theorem a11491 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0287.g11491 ⟨trivial, a11490, trivial, trivial, trivial, trivial⟩

theorem a11492 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0287.g11492 ⟨a11491, a11488, a11479, trivial⟩

theorem a11493 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11493 ⟨trivial, a11492, trivial⟩

theorem a11494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0287.g11494 ⟨trivial, trivial, trivial, trivial⟩

theorem a11495 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11495 ⟨trivial, a11494, trivial⟩

theorem a11496 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0287.g11496 ⟨trivial, a11495, trivial, trivial, trivial⟩

theorem a11497 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0287.g11497 ⟨trivial, trivial, trivial⟩

theorem a11498 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11498 ⟨trivial, a11497, trivial⟩

theorem a11499 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0287.g11499 ⟨trivial, a11498, trivial, trivial, trivial⟩

theorem a11500 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0287.g11500 ⟨trivial, trivial, trivial⟩

theorem a11501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0287.g11501 ⟨trivial, a11500, trivial, trivial, trivial⟩

theorem a11502 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11502 ⟨trivial, a11501, trivial⟩

theorem a11503 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0287.g11503 ⟨trivial, a11502, trivial, a11499, trivial⟩

theorem a11504 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11504 ⟨trivial, a11503, trivial⟩

theorem a11505 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0287.g11505 ⟨trivial, a11504, trivial, trivial, trivial, trivial, a11496, trivial⟩

theorem a11506 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0287.g11506 ⟨a11505, a11493, trivial, trivial, a11471, trivial⟩

theorem a11507 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0287.g11507 ⟨a11506, a11456, trivial⟩

theorem a11508 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0287.g11508 ⟨trivial, trivial, trivial⟩

theorem a11509 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11509 ⟨trivial, a11508, trivial⟩

theorem a11510 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0287.g11510 ⟨a11509, trivial⟩

theorem a11511 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0287.g11511 ⟨a11510, a11507, trivial⟩

theorem a11512 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0287.g11512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11513 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11513 ⟨trivial, a11512, trivial⟩

theorem a11514 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0287.g11514 ⟨trivial, a11513, trivial⟩

theorem a11515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0287.g11515 ⟨trivial, a11514, trivial, trivial, trivial, trivial⟩

theorem a11516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0287.g11516 ⟨a11515, trivial, trivial⟩

theorem a11517 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0287.g11517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11518 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0287.g11518 ⟨a11517, a11516, trivial⟩

theorem a11519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0287.g11519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
