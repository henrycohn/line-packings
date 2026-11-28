module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0084
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0085
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0086
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0087
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0011
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0020

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a3360 : GoodAt (mkPar 10 4) tab10 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0084.g3360 ⟨a3359, a1775, trivial⟩

theorem a3361 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0084.g3361 ⟨trivial, trivial, trivial⟩

theorem a3362 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0084.g3362 ⟨trivial, trivial, trivial⟩

theorem a3363 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0084.g3363 ⟨trivial, trivial, trivial, trivial, a3362, trivial⟩

theorem a3364 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0084.g3364 ⟨a3363, a3361, trivial, trivial⟩

theorem a3365 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0084.g3365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3366 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0084.g3366 ⟨trivial, trivial, trivial, trivial, a3365, trivial⟩

theorem a3367 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0084.g3367 ⟨a3366, a3364, trivial⟩

theorem a3368 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3368 ⟨trivial, trivial, trivial, trivial⟩

theorem a3369 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0084.g3369 ⟨a3368, trivial⟩

theorem a3370 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0084.g3370 ⟨a3369, trivial⟩

theorem a3371 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3371 ⟨trivial, trivial, trivial, trivial⟩

theorem a3372 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3372 ⟨trivial, trivial, trivial, trivial⟩

theorem a3373 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0084.g3373 ⟨a3372, trivial⟩

theorem a3374 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0084.g3374 ⟨trivial, a3373, a3371, trivial⟩

theorem a3375 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0084.g3375 ⟨a3374, a3370, a3367, trivial⟩

theorem a3376 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0084.g3376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3377 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0084.g3377 ⟨a3376, trivial, trivial, trivial⟩

theorem a3378 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0084.g3378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3379 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0084.g3379 ⟨a3378, trivial, trivial, trivial, trivial⟩

theorem a3380 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0084.g3380 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3381 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0084.g3381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3382 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0084.g3382 ⟨a3381, trivial, trivial, trivial, a3380, trivial⟩

theorem a3383 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0084.g3383 ⟨a3382, trivial, a3379, trivial⟩

theorem a3384 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3384 ⟨trivial, a3383, trivial⟩

theorem a3385 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3385 ⟨trivial, trivial, trivial, trivial⟩

theorem a3386 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0084.g3386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3387 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0084.g3387 ⟨a3386, trivial, trivial, trivial, a3385, trivial⟩

theorem a3388 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0084.g3388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3389 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0084.g3389 ⟨trivial, trivial, trivial, trivial, trivial, a3388, trivial⟩

theorem a3390 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0084.g3390 ⟨a3389, trivial, a3387, trivial⟩

theorem a3391 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0084.g3391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3392 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0084.g3392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3393 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0084.g3393 ⟨a3392, trivial, trivial, a3391, trivial⟩

theorem a3394 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3394 ⟨trivial, a3393, trivial⟩

theorem a3395 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0084.g3395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3396 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0084.g3396 ⟨trivial, trivial, trivial, a3395, trivial⟩

theorem a3397 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0084.g3397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3398 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3398 ⟨trivial, a3397, trivial⟩

theorem a3399 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0084.g3399 ⟨trivial, a3398, trivial, trivial, trivial, a3396, trivial⟩

theorem a3400 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0085.g3400 ⟨a3399, a3394, trivial, trivial, trivial, a3390, trivial⟩

theorem a3401 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0085.g3401 ⟨a3400, a3384, a3377, trivial, trivial⟩

theorem a3402 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0085.g3402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3403 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3403 ⟨trivial, trivial, trivial, trivial⟩

theorem a3404 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0085.g3404 ⟨trivial, trivial, trivial⟩

theorem a3405 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3406 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0085.g3406 ⟨a3405, trivial, trivial, trivial, a3404, trivial⟩

theorem a3407 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3408 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0085.g3408 ⟨a3407, trivial, a3406, trivial⟩

theorem a3409 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3409 ⟨trivial, a3408, trivial⟩

theorem a3410 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3411 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0085.g3411 ⟨trivial, trivial, trivial, a3410, trivial⟩

theorem a3412 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3413 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0085.g3413 ⟨trivial, trivial, trivial, a3412, trivial⟩

theorem a3414 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3414 ⟨trivial, a3413, trivial⟩

theorem a3415 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0085.g3415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3416 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0085.g3416 ⟨a3415, a3414, trivial, trivial, trivial, trivial, trivial, a3411, trivial⟩

theorem a3417 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0085.g3417 ⟨a3416, a3409, a3403, a3402, trivial, trivial⟩

theorem a3418 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0085.g3418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3419 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3420 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0085.g3420 ⟨a3419, trivial, trivial, a3418, trivial⟩

theorem a3421 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3421 ⟨trivial, a3420, trivial⟩

theorem a3422 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0085.g3422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3423 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0085.g3423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3422, trivial⟩

theorem a3424 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0085.g3424 ⟨a3423, a3421, trivial, trivial, trivial, trivial⟩

theorem a3425 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3425 ⟨trivial, a3424, trivial⟩

theorem a3426 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3427 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0085.g3427 ⟨trivial, trivial, trivial, a3426, trivial⟩

theorem a3428 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3428 ⟨trivial, a3427, trivial⟩

theorem a3429 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0085.g3429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3430 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0085.g3430 ⟨a3429, a3428, trivial, trivial, trivial, trivial, trivial⟩

theorem a3431 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0085.g3431 ⟨trivial, trivial, trivial⟩

theorem a3432 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0085.g3432 ⟨trivial, a3431, trivial, trivial, trivial, trivial, trivial⟩

theorem a3433 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3433 ⟨trivial, a3432, trivial⟩

theorem a3434 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3435 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0085.g3435 ⟨a3434, a3433, trivial, trivial, trivial, trivial, a3430, trivial⟩

theorem a3436 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0085.g3436 ⟨a3435, a3425, trivial, trivial, trivial, a3417, trivial⟩

theorem a3437 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3437 ⟨a3436, a3401, trivial⟩

theorem a3438 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0085.g3438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3439 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0085.g3439 ⟨a3438, trivial, trivial, trivial, trivial⟩

theorem a3440 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0086.g3440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3441 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3441 ⟨a3440, a3439, trivial⟩

theorem a3442 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3442 ⟨trivial, a3441, trivial⟩

theorem a3443 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3443 ⟨a3442, a3437, trivial⟩

theorem a3444 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3445 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3445 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3446 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0086.g3446 ⟨trivial, trivial, trivial, trivial, trivial, a3445, trivial⟩

theorem a3447 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0086.g3447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3448 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0086.g3448 ⟨a3447, trivial, trivial, a3446, trivial⟩

theorem a3449 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3449 ⟨trivial, a3448, trivial⟩

theorem a3450 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0086.g3450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3451 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0086.g3451 ⟨trivial, trivial, trivial, a3450, trivial⟩

theorem a3452 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3453 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3453 ⟨trivial, a3452, trivial⟩

theorem a3454 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0086.g3454 ⟨trivial, a3453, trivial, trivial, trivial, trivial, a3451, trivial⟩

theorem a3455 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0086.g3455 ⟨a3454, a3449, a3444, trivial, trivial⟩

theorem a3456 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3457 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3457 ⟨trivial, a3456, trivial⟩

theorem a3458 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0086.g3458 ⟨trivial, a3457, trivial, trivial, trivial, trivial⟩

theorem a3459 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3459 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3460 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3460 ⟨trivial, a3459, trivial⟩

theorem a3461 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0086.g3461 ⟨trivial, a3460, trivial, trivial, trivial, a3458, trivial⟩

theorem a3462 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3462 ⟨a3461, a3455, trivial⟩

theorem a3463 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3464 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3465 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3465 ⟨trivial, a3464, trivial⟩

theorem a3466 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0086.g3466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3467 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0086.g3467 ⟨a3466, a3465, a3463, trivial⟩

theorem a3468 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0086.g3468 ⟨trivial, trivial, a3467, trivial⟩

theorem a3469 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3469 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3470 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0086.g3470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3471 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0086.g3471 ⟨a3470, trivial, trivial, a3469, trivial⟩

theorem a3472 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3472 ⟨trivial, a3471, trivial⟩

theorem a3473 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3474 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0086.g3474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3473, trivial⟩

theorem a3475 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0086.g3475 ⟨a3474, a3472, trivial, trivial, trivial, trivial⟩

theorem a3476 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3477 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0086.g3477 ⟨trivial, trivial, trivial, a3476, trivial⟩

theorem a3478 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3478 ⟨trivial, a3477, trivial⟩

theorem a3479 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3480 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0087.g3480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3479, trivial⟩

theorem a3481 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0087.g3481 ⟨a3480, a3478, trivial, trivial, trivial, trivial⟩

theorem a3482 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3482 ⟨trivial, a3481, trivial⟩

theorem a3483 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0087.g3483 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3484 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3484 ⟨trivial, a3483, trivial⟩

theorem a3485 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0087.g3485 ⟨trivial, a3484, trivial, trivial, trivial, trivial, trivial⟩

theorem a3486 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0087.g3486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3487 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3487 ⟨trivial, a3486, trivial⟩

theorem a3488 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0087.g3488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3489 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0087.g3489 ⟨a3488, a3487, trivial, trivial, trivial, trivial, a3485, trivial⟩

theorem a3490 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0087.g3490 ⟨a3489, a3482, a3475, trivial⟩

theorem a3491 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3491 ⟨trivial, trivial, trivial, trivial⟩

theorem a3492 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3492 ⟨a3491, trivial⟩

theorem a3493 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0087.g3493 ⟨a3492, a3490, trivial⟩

theorem a3494 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3495 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3495 ⟨trivial, a3494, trivial⟩

theorem a3496 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0087.g3496 ⟨trivial, a3495, trivial, trivial, trivial, trivial⟩

theorem a3497 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3498 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3498 ⟨trivial, a3497, trivial⟩

theorem a3499 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0087.g3499 ⟨trivial, a3498, a3496, trivial⟩

theorem a3500 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0087.g3500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3501 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3501 ⟨a3500, trivial⟩

theorem a3502 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0087.g3502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3503 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0087.g3503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3504 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3504 ⟨trivial, a3503, trivial⟩

theorem a3505 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0087.g3505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3506 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0087.g3506 ⟨a3505, a3504, trivial, a3502, trivial⟩

theorem a3507 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3507 ⟨a3506, trivial⟩

theorem a3508 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3508 ⟨trivial, trivial, trivial, trivial⟩

theorem a3509 : GoodAt (mkPar 10 4) tab10 [3, 3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3509 ⟨a3508, trivial⟩

theorem a3510 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0087.g3510 ⟨a3509, a3507, a3501, a3499, trivial⟩

theorem a3511 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0087.g3511 ⟨a3510, a3493, a3468, a3462, trivial⟩

theorem a3512 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0087.g3512 ⟨a3511, a3443, a3375, trivial⟩

theorem a3513 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3513 ⟨a3512, trivial⟩

theorem a3514 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3515 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0087.g3515 ⟨a3514, trivial, trivial⟩

theorem a3516 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3516 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3517 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0087.g3517 ⟨trivial, trivial, trivial, trivial, a3516, trivial⟩

theorem a3518 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3518 ⟨a3517, trivial⟩

theorem a3519 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
