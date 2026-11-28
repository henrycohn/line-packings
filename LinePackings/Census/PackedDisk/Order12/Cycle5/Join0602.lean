module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2408
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2409
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2410
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2411
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0601

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96320 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2408.g96320 ⟨trivial, a96319, a96313, trivial⟩

theorem a96321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2408.g96321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2408.g96322 ⟨a96321, trivial, trivial⟩

theorem a96323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96323 ⟨trivial, a96322, trivial⟩

theorem a96324 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96324 ⟨trivial, a96323, trivial⟩

theorem a96325 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2408.g96325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96326 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2408.g96326 ⟨a96325, a96324, trivial, trivial⟩

theorem a96327 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2408.g96327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96328 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2408.g96328 ⟨a96327, trivial, trivial, trivial, trivial⟩

theorem a96329 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2408.g96329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2408.g96330 ⟨a96329, trivial, trivial, trivial, trivial⟩

theorem a96331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96331 ⟨trivial, a96330, trivial⟩

theorem a96332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2408.g96332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96333 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2408.g96333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96334 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96334 ⟨trivial, a96333, trivial⟩

theorem a96335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2408.g96335 ⟨trivial, a96334, trivial, trivial, trivial, trivial, a96332, trivial⟩

theorem a96336 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2408.g96336 ⟨a96335, a96331, a96328, trivial⟩

theorem a96337 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2408.g96337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96338 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2408.g96338 ⟨a96337, trivial, trivial, trivial, trivial⟩

theorem a96339 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2408.g96339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2408.g96340 ⟨a96339, trivial, trivial, trivial, trivial⟩

theorem a96341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96341 ⟨trivial, a96340, trivial⟩

theorem a96342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2408.g96342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96343 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2408.g96343 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96344 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96344 ⟨trivial, a96343, trivial⟩

theorem a96345 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2408.g96345 ⟨trivial, a96344, trivial, trivial, trivial, trivial, a96342, trivial⟩

theorem a96346 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2408.g96346 ⟨a96345, a96341, a96338, trivial⟩

theorem a96347 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96347 ⟨trivial, a96346, trivial⟩

theorem a96348 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2408.g96348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96349 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2408.g96349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96350 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96350 ⟨trivial, a96349, trivial⟩

theorem a96351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2408.g96351 ⟨trivial, a96350, trivial, a96348, trivial⟩

theorem a96352 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2408.g96352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96353 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2408.g96353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96354 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96354 ⟨trivial, a96353, trivial⟩

theorem a96355 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2408.g96355 ⟨trivial, a96354, trivial, a96352, trivial⟩

theorem a96356 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2408.g96356 ⟨trivial, a96355, trivial⟩

theorem a96357 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2408.g96357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96358 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2408.g96358 ⟨a96357, a96356, trivial, trivial, trivial, trivial, a96351, trivial⟩

theorem a96359 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2408.g96359 ⟨a96358, a96347, a96336, trivial⟩

theorem a96360 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2409.g96360 ⟨a96359, trivial⟩

theorem a96361 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2409.g96361 ⟨trivial, trivial, trivial, trivial⟩

theorem a96362 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2409.g96362 ⟨a96361, trivial⟩

theorem a96363 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2409.g96363 ⟨a96362, a96360, a96326, trivial⟩

theorem a96364 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2409.g96364 ⟨trivial, trivial, trivial⟩

theorem a96365 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2409.g96365 ⟨trivial, a96364, trivial, trivial, trivial, trivial, trivial⟩

theorem a96366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2409.g96366 ⟨a96365, trivial, trivial, trivial⟩

theorem a96367 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96368 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96368 ⟨trivial, a96367, trivial⟩

theorem a96369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2409.g96369 ⟨trivial, a96368, trivial, trivial, trivial, trivial, trivial⟩

theorem a96370 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2409.g96370 ⟨a96369, a96366, trivial⟩

theorem a96371 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2409.g96371 ⟨trivial, trivial, trivial, trivial⟩

theorem a96372 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96374 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96374 ⟨trivial, a96373, trivial⟩

theorem a96375 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2409.g96375 ⟨trivial, a96374, a96372, trivial⟩

theorem a96376 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96376 ⟨trivial, a96375, trivial⟩

theorem a96377 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2409.g96377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96378 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2409.g96378 ⟨a96377, a96376, trivial, trivial, trivial, a96371, trivial⟩

theorem a96379 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2409.g96379 ⟨a96378, a96370, trivial⟩

theorem a96380 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96380 ⟨trivial, a96379, trivial⟩

theorem a96381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2409.g96381 ⟨trivial, trivial, trivial, trivial⟩

theorem a96382 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96382 ⟨trivial, a96381, trivial⟩

theorem a96383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2409.g96383 ⟨trivial, trivial, trivial, trivial⟩

theorem a96384 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96384 ⟨trivial, a96383, trivial⟩

theorem a96385 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96385 ⟨trivial, a96384, trivial⟩

theorem a96386 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2409.g96386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96387 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2409.g96387 ⟨a96386, a96385, a96382, trivial⟩

theorem a96388 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96389 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2409.g96389 ⟨a96388, trivial⟩

theorem a96390 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96391 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96391 ⟨trivial, a96390, trivial⟩

theorem a96392 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2409.g96392 ⟨trivial, a96391, trivial, trivial⟩

theorem a96393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2409.g96394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96395 ⟨trivial, a96394, trivial⟩

theorem a96396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2409.g96396 ⟨trivial, a96395, a96393, trivial⟩

theorem a96397 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2409.g96397 ⟨trivial, a96396, trivial⟩

theorem a96398 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2409.g96398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96399 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2409.g96399 ⟨a96398, a96397, a96392, trivial⟩

theorem a96400 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2410.g96400 ⟨a96399, trivial⟩

theorem a96401 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2410.g96401 ⟨trivial, trivial, trivial, trivial⟩

theorem a96402 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2410.g96402 ⟨a96401, trivial⟩

theorem a96403 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2410.g96403 ⟨a96402, a96400, a96389, trivial, trivial, a96387, trivial⟩

theorem a96404 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2410.g96404 ⟨a96403, a96380, a96363, a96320, trivial, a96306, trivial⟩

theorem a96405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2410.g96405 ⟨a96404, a96284, trivial, trivial⟩

theorem a96406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2410.g96406 ⟨a96405, trivial, trivial⟩

theorem a96407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2410.g96407 ⟨trivial, trivial, trivial⟩

theorem a96408 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2410.g96408 ⟨trivial, a96407, trivial, trivial⟩

theorem a96409 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96409 ⟨trivial, a96408, trivial⟩

theorem a96410 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2410.g96410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96411 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2410.g96411 ⟨a96410, trivial, a96409, trivial⟩

theorem a96412 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2410.g96412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2410.g96413 ⟨a96412, trivial, trivial⟩

theorem a96414 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96414 ⟨trivial, a96413, trivial⟩

theorem a96415 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2410.g96415 ⟨trivial, a96414, trivial, trivial⟩

theorem a96416 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2410.g96416 ⟨trivial, trivial, a96415, trivial⟩

theorem a96417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2410.g96417 ⟨trivial, trivial, trivial, trivial⟩

theorem a96418 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96418 ⟨trivial, a96417, trivial⟩

theorem a96419 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2410.g96419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96420 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2410.g96420 ⟨trivial, trivial, a96419, trivial⟩

theorem a96421 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96421 ⟨trivial, a96420, trivial⟩

theorem a96422 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2410.g96422 ⟨trivial, a96421, trivial, trivial, trivial, trivial⟩

theorem a96423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2410.g96423 ⟨a96422, a96418, trivial, trivial⟩

theorem a96424 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96424 ⟨trivial, a96423, trivial⟩

theorem a96425 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2410.g96425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96426 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96426 ⟨trivial, a96425, trivial⟩

theorem a96427 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96427 ⟨trivial, a96426, trivial⟩

theorem a96428 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2410.g96428 ⟨trivial, a96427, trivial, trivial, trivial, trivial, trivial⟩

theorem a96429 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2410.g96429 ⟨a96428, a96424, trivial⟩

theorem a96430 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96430 ⟨trivial, a96429, trivial⟩

theorem a96431 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2410.g96431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2410.g96432 ⟨trivial, trivial, trivial, trivial⟩

theorem a96433 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96433 ⟨trivial, a96432, trivial⟩

theorem a96434 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2410.g96434 ⟨trivial, a96433, trivial, trivial⟩

theorem a96435 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2410.g96435 ⟨trivial, trivial, a96434, trivial⟩

theorem a96436 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2410.g96436 ⟨trivial, trivial, trivial, trivial⟩

theorem a96437 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96437 ⟨trivial, a96436, trivial⟩

theorem a96438 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2410.g96438 ⟨trivial, trivial, a96437, trivial⟩

theorem a96439 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2410.g96439 ⟨trivial, a96438, trivial⟩

theorem a96440 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2411.g96440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96441 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2411.g96441 ⟨a96440, a96439, trivial, trivial, a96435, trivial, trivial, trivial, trivial, a96431, trivial⟩

theorem a96442 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2411.g96442 ⟨a96441, a96430, a96416, trivial, trivial, a96411, trivial⟩

theorem a96443 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2411.g96443 ⟨a96442, trivial, trivial⟩

theorem a96444 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2411.g96444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2411.g96445 ⟨a96444, trivial, trivial, trivial⟩

theorem a96446 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96446 ⟨trivial, trivial, trivial, trivial⟩

theorem a96447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2411.g96447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96448 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2411.g96448 ⟨a96447, a96446, trivial⟩

theorem a96449 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96449 ⟨trivial, trivial, trivial, trivial⟩

theorem a96450 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96450 ⟨trivial, a96449, trivial⟩

theorem a96451 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2411.g96451 ⟨trivial, a96450, trivial, trivial, trivial, trivial, trivial⟩

theorem a96452 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2411.g96452 ⟨a96451, a96448, trivial⟩

theorem a96453 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96453 ⟨trivial, a96452, trivial⟩

theorem a96454 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96454 ⟨trivial, trivial, trivial, trivial⟩

theorem a96455 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96455 ⟨trivial, a96454, trivial⟩

theorem a96456 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2411.g96456 ⟨trivial, a96455, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96457 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2411.g96457 ⟨a96456, a96453, trivial, trivial, trivial, a96445, trivial⟩

theorem a96458 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2411.g96458 ⟨a96457, trivial, trivial⟩

theorem a96459 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96459 ⟨trivial, a96458, trivial⟩

theorem a96460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2411.g96460 ⟨trivial, trivial, trivial⟩

theorem a96461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2411.g96461 ⟨trivial, a96460, trivial, trivial⟩

theorem a96462 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96462 ⟨trivial, a96461, trivial⟩

theorem a96463 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2411.g96463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96464 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2411.g96464 ⟨a96463, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2411.g96465 ⟨a96464, a96462, trivial⟩

theorem a96466 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96466 ⟨trivial, a96465, trivial⟩

theorem a96467 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96467 ⟨trivial, trivial, trivial, trivial⟩

theorem a96468 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96468 ⟨trivial, a96467, trivial⟩

theorem a96469 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2411.g96469 ⟨trivial, a96468, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96470 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2411.g96470 ⟨a96469, a96466, trivial, trivial⟩

theorem a96471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96471 ⟨trivial, trivial, trivial, trivial⟩

theorem a96472 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96472 ⟨trivial, a96471, trivial⟩

theorem a96473 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2411.g96473 ⟨trivial, a96472, trivial, trivial, trivial⟩

theorem a96474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2411.g96474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96475 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2411.g96475 ⟨a96474, trivial, trivial⟩

theorem a96476 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2411.g96476 ⟨trivial, trivial, trivial, trivial⟩

theorem a96477 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2411.g96477 ⟨trivial, trivial, a96476, trivial, trivial, trivial, trivial, trivial⟩

theorem a96478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2411.g96478 ⟨a96477, trivial, a96475, trivial⟩

theorem a96479 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2411.g96479 ⟨trivial, a96478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
