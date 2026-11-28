module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0084
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0085
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0086
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0087
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0020

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a3360 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3360 ⟨trivial, a3359, trivial⟩

theorem a3361 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0084.g3361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3362 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0084.g3362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3363 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0084.g3363 ⟨a3362, trivial, trivial⟩

theorem a3364 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3364 ⟨trivial, a3363, trivial⟩

theorem a3365 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0084.g3365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3366 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0084.g3366 ⟨a3365, a3364, a3361, trivial, trivial⟩

theorem a3367 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0084.g3367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0084.g3368 ⟨a3367, trivial, trivial, trivial⟩

theorem a3369 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3369 ⟨trivial, a3368, trivial⟩

theorem a3370 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0084.g3370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3371 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0084.g3371 ⟨a3370, a3369, trivial, trivial, trivial⟩

theorem a3372 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3372 ⟨trivial, a3371, trivial⟩

theorem a3373 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0084.g3373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3374 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0084.g3374 ⟨a3373, a3372, trivial, trivial, trivial, trivial, a3366, trivial⟩

theorem a3375 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0084.g3375 ⟨a3374, a3360, a3326, a3323, trivial⟩

theorem a3376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3376 ⟨trivial, trivial, trivial, trivial⟩

theorem a3377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3377 ⟨trivial, a3376, trivial⟩

theorem a3378 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0084.g3378 ⟨trivial, a3377, trivial, trivial⟩

theorem a3379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3379 ⟨trivial, a3378, trivial⟩

theorem a3380 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3380 ⟨trivial, a3379, trivial⟩

theorem a3381 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0084.g3381 ⟨a3380, trivial⟩

theorem a3382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3382 ⟨trivial, trivial, trivial, trivial⟩

theorem a3383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3383 ⟨trivial, a3382, trivial⟩

theorem a3384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0084.g3384 ⟨trivial, a3383, trivial, trivial⟩

theorem a3385 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3385 ⟨trivial, a3384, trivial⟩

theorem a3386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3386 ⟨trivial, trivial, trivial, trivial⟩

theorem a3387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3387 ⟨trivial, a3386, trivial⟩

theorem a3388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0084.g3388 ⟨trivial, a3387, trivial, trivial⟩

theorem a3389 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3389 ⟨trivial, a3388, trivial⟩

theorem a3390 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0084.g3390 ⟨trivial, a3389, trivial⟩

theorem a3391 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0084.g3391 ⟨trivial, a3390, a3385, trivial⟩

theorem a3392 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0084.g3392 ⟨a3391, a3381, trivial⟩

theorem a3393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3393 ⟨trivial, trivial, trivial, trivial⟩

theorem a3394 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0084.g3394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0084.g3395 ⟨a3394, trivial, trivial, trivial, trivial, a3393, trivial⟩

theorem a3396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0084.g3396 ⟨a3395, trivial, trivial⟩

theorem a3397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0084.g3397 ⟨trivial, trivial, a3396, trivial⟩

theorem a3398 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0084.g3398 ⟨trivial, trivial, trivial, trivial⟩

theorem a3399 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0084.g3399 ⟨trivial, trivial, trivial, trivial, trivial, a3398, trivial⟩

theorem a3400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0085.g3400 ⟨a3399, trivial, trivial, trivial⟩

theorem a3401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3401 ⟨trivial, a3400, trivial⟩

theorem a3402 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0085.g3402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3403 ⟨trivial, a3402, trivial⟩

theorem a3404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0085.g3404 ⟨trivial, trivial, trivial, trivial, a3403, trivial⟩

theorem a3405 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3405 ⟨a3404, a3401, trivial⟩

theorem a3406 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3406 ⟨trivial, trivial, trivial, trivial⟩

theorem a3407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0085.g3407 ⟨trivial, trivial, trivial, trivial, trivial, a3406, trivial⟩

theorem a3408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0085.g3408 ⟨a3407, trivial, a3405, trivial⟩

theorem a3409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3409 ⟨trivial, trivial, trivial, trivial⟩

theorem a3410 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0085.g3410 ⟨trivial, trivial, a3409, trivial⟩

theorem a3411 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0085.g3411 ⟨trivial, trivial, trivial⟩

theorem a3412 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0085.g3412 ⟨trivial, a3411, a3410, trivial⟩

theorem a3413 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0085.g3413 ⟨trivial, trivial, trivial⟩

theorem a3414 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0085.g3414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3415 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3415 ⟨a3414, a3413, trivial⟩

theorem a3416 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0085.g3416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3417 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0085.g3417 ⟨a3416, trivial, trivial⟩

theorem a3418 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0085.g3418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3419 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3419 ⟨a3418, a3417, trivial⟩

theorem a3420 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3420 ⟨trivial, a3419, trivial⟩

theorem a3421 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0085.g3421 ⟨trivial, a3420, a3415, trivial⟩

theorem a3422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0085.g3422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3423 ⟨trivial, a3422, trivial⟩

theorem a3424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0085.g3424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3425 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3425 ⟨a3424, a3423, trivial⟩

theorem a3426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3426 ⟨trivial, trivial, trivial, trivial⟩

theorem a3427 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0085.g3427 ⟨trivial, trivial, trivial, trivial, a3426, trivial⟩

theorem a3428 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0085.g3428 ⟨a3427, a3425, trivial⟩

theorem a3429 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3429 ⟨trivial, a3428, trivial⟩

theorem a3430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0085.g3430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3431 ⟨trivial, a3430, trivial⟩

theorem a3432 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0085.g3432 ⟨trivial, trivial, a3431, trivial⟩

theorem a3433 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0085.g3433 ⟨trivial, trivial, trivial, a3432, trivial⟩

theorem a3434 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3434 ⟨trivial, trivial, trivial, trivial⟩

theorem a3435 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0085.g3435 ⟨trivial, trivial, a3434, trivial⟩

theorem a3436 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3436 ⟨trivial, trivial, trivial, trivial⟩

theorem a3437 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0085.g3437 ⟨trivial, trivial, trivial, trivial⟩

theorem a3438 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0085.g3438 ⟨trivial, trivial, a3437, trivial⟩

theorem a3439 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0085.g3439 ⟨trivial, a3438, trivial⟩

theorem a3440 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0086.g3440 ⟨trivial, a3439, a3436, trivial⟩

theorem a3441 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3441 ⟨trivial, trivial, trivial, trivial⟩

theorem a3442 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3442 ⟨trivial, a3441, trivial⟩

theorem a3443 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0086.g3443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3444 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0086.g3444 ⟨a3443, a3442, a3440, trivial, a3435, trivial, trivial, trivial, a3433, trivial⟩

theorem a3445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0086.g3445 ⟨a3444, a3429, a3421, a3412, trivial, trivial, a3408, trivial⟩

theorem a3446 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0086.g3446 ⟨a3445, trivial, trivial⟩

theorem a3447 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0086.g3447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3448 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0086.g3448 ⟨a3447, trivial, trivial⟩

theorem a3449 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3449 ⟨trivial, a3448, trivial⟩

theorem a3450 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3450 ⟨a3449, a3446, trivial⟩

theorem a3451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3451 ⟨trivial, trivial, trivial, trivial⟩

theorem a3452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0086.g3452 ⟨trivial, trivial, trivial⟩

theorem a3453 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3453 ⟨trivial, a3452, trivial⟩

theorem a3454 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3454 ⟨trivial, a3453, trivial⟩

theorem a3455 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3455 ⟨trivial, a3454, trivial⟩

theorem a3456 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0086.g3456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3457 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0086.g3457 ⟨a3456, a3455, trivial, trivial, trivial, trivial, trivial, a3451, trivial⟩

theorem a3458 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0086.g3458 ⟨a3457, trivial, trivial⟩

theorem a3459 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3459 ⟨trivial, trivial, trivial, trivial⟩

theorem a3460 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0086.g3460 ⟨trivial, trivial, a3459, trivial⟩

theorem a3461 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0086.g3461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0086.g3462 ⟨a3461, trivial, trivial, trivial⟩

theorem a3463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3463 ⟨trivial, a3462, trivial⟩

theorem a3464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3465 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3465 ⟨a3464, a3463, trivial⟩

theorem a3466 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0086.g3466 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0086.g3467 ⟨a3466, a3465, trivial⟩

theorem a3468 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3468 ⟨trivial, a3467, trivial⟩

theorem a3469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3469 ⟨trivial, trivial, trivial, trivial⟩

theorem a3470 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3470 ⟨trivial, trivial, trivial, trivial⟩

theorem a3471 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3471 ⟨trivial, a3470, trivial⟩

theorem a3472 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0086.g3472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3473 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0086.g3473 ⟨a3472, a3471, trivial, trivial, trivial, trivial, trivial, a3469, trivial⟩

theorem a3474 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0086.g3474 ⟨a3473, a3468, trivial, trivial⟩

theorem a3475 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3475 ⟨trivial, a3474, trivial⟩

theorem a3476 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0086.g3476 ⟨trivial, trivial, trivial, trivial⟩

theorem a3477 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0086.g3477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3478 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0086.g3478 ⟨trivial, a3477, trivial⟩

theorem a3479 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0086.g3479 ⟨trivial, a3478, trivial, trivial, trivial, trivial, trivial, a3476, trivial⟩

theorem a3480 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0087.g3480 ⟨a3479, a3475, a3460, trivial, trivial, trivial, a3458, trivial⟩

theorem a3481 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0087.g3481 ⟨a3480, a3450, a3397, trivial, trivial⟩

theorem a3482 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3482 ⟨trivial, trivial, trivial⟩

theorem a3483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0087.g3483 ⟨trivial, trivial, a3482, trivial⟩

theorem a3484 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3484 ⟨trivial, trivial, trivial⟩

theorem a3485 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3485 ⟨trivial, a3484, trivial⟩

theorem a3486 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3486 ⟨trivial, trivial, trivial⟩

theorem a3487 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3487 ⟨trivial, a3486, trivial⟩

theorem a3488 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3488 ⟨trivial, a3487, trivial⟩

theorem a3489 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0087.g3489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3490 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3490 ⟨trivial, trivial, trivial, trivial⟩

theorem a3491 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3491 ⟨trivial, a3490, trivial⟩

theorem a3492 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0087.g3492 ⟨trivial, a3491, trivial, trivial, trivial, trivial, trivial, a3489, trivial⟩

theorem a3493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0087.g3493 ⟨a3492, a3488, a3485, trivial, trivial, a3483, trivial⟩

theorem a3494 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0087.g3494 ⟨a3493, trivial, trivial⟩

theorem a3495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3495 ⟨trivial, a3494, trivial⟩

theorem a3496 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3496 ⟨trivial, a3495, trivial⟩

theorem a3497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0087.g3498 ⟨a3497, trivial, trivial⟩

theorem a3499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3499 ⟨trivial, a3498, trivial⟩

theorem a3500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0087.g3500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3501 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0087.g3501 ⟨a3500, a3499, trivial⟩

theorem a3502 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0087.g3502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0087.g3503 ⟨a3502, trivial, a3501, trivial⟩

theorem a3504 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3504 ⟨trivial, trivial, trivial, trivial⟩

theorem a3505 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3505 ⟨trivial, a3504, trivial⟩

theorem a3506 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3506 ⟨trivial, a3505, trivial⟩

theorem a3507 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3507 ⟨trivial, trivial, trivial⟩

theorem a3508 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3508 ⟨trivial, a3507, trivial⟩

theorem a3509 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3509 ⟨trivial, trivial, trivial⟩

theorem a3510 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3510 ⟨trivial, a3509, trivial⟩

theorem a3511 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3511 ⟨trivial, a3510, trivial⟩

theorem a3512 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0087.g3512 ⟨trivial, a3511, a3508, trivial⟩

theorem a3513 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0087.g3513 ⟨trivial, trivial, trivial⟩

theorem a3514 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0087.g3514 ⟨a3513, trivial⟩

theorem a3515 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3515 ⟨trivial, trivial, trivial, trivial⟩

theorem a3516 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0087.g3516 ⟨trivial, trivial, trivial, a3515, trivial⟩

theorem a3517 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3517 ⟨trivial, trivial, trivial, trivial⟩

theorem a3518 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0087.g3518 ⟨trivial, trivial, trivial, trivial⟩

theorem a3519 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0087.g3519 ⟨trivial, a3518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
